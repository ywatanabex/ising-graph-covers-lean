module
public import IsingGraphCovers.Paper04.Slow

/-! A concrete Metropolis chain on all labelled wirings. Its stationary
distribution is the tilt of the true spin sum, including at negative orders. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Chain Filter Finset
open scoped Classical Topology

variable {n : ℕ} {J x y : ℝ}
def proposal (n : ℕ) (a b : States n) :=
  (switchCount a b : ℝ) / (Fintype.card (Fin 6 × Fin (n+1) × Fin (n+1)) : ℝ)

theorem proposal_ok (n : ℕ) : Proposal (proposal n) := by
  refine ⟨fun _ _ => by unfold proposal; positivity,fun a b => ?_,fun a => ?_⟩
  · rw [proposal,proposal,switchCount_symm]
  unfold proposal
  rw [← sum_div]
  apply div_le_one_of_le₀ _ (by positivity)
  have h (b : States n) : switchCount a b =
      ∑ p : Fin 6 × Fin (n+1) × Fin (n+1), if Wiring.switch a p.1 p.2.1 p.2.2 = b then 1 else 0 :=
    by simp [switchCount]
  rw [← Nat.cast_sum]
  simp_rw [h]
  rw [sum_comm]
  simp

def μ (J : ℝ) (q : ℕ → ℝ) (n : ℕ) := (covers J n).prob (q n)
def moves (J : ℝ) (q : ℕ → ℝ) (n : ℕ) := metropolis (proposal n) (μ J q n)

theorem stochastic (J : ℝ) (q : ℕ → ℝ) (n : ℕ) : Stochastic (moves J q n) :=
  metropolis_stochastic (proposal_ok n) ((covers J n).prob_pos _)

theorem stationary_moves (J : ℝ) (q : ℕ → ℝ) (n : ℕ) : Stationary (moves J q n) (μ J q n) :=
  (metropolis_reversible (proposal_ok n) ((covers J n).prob_pos _)).stationary (stochastic J q n)

theorem step_bound (H : Law J) (q : ℕ → ℝ) {a b : States n}
    (pos : 0 < moves J q n a b) :
    |X J n a - X J n b| ≤ (4*|J| / size n) / gain J := by
  have ha := H.count.ha
  by_cases e : b = a
  · rw [e,sub_self,abs_zero]
    exact div_nonneg (div_nonneg (by positivity) (size_pos n).le) ha.le
  have cnt : 0 < switchCount a b := by
    by_contra! h
    simp [moves,metropolis,Chain.offDiag,e,proposal,Nat.eq_zero_of_le_zero h] at pos
  obtain ⟨⟨e,i,j⟩,hij⟩ := card_pos.mp cnt
  have eq : Wiring.switch a e i j = b := (mem_filter.mp hij).2
  have bd : |log (base.coverZ (couplings J) 0 b) - log (base.coverZ (couplings J) 0 a)| ≤ 4*|J| :=
    eq ▸ base.switch_logZ (couplings J) a e i j 0
  unfold X Graph.normalized
  rw [H.cost,← sub_div,sub_sub_sub_cancel_right,
    ← sub_div,abs_div,abs_div,abs_of_pos ha,abs_of_pos (size_pos n),abs_sub_comm]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right bd (size_pos n).le) ha.le

theorem local_moves (H : Law J) (q : ℕ → ℝ) : LocalMoves (moves J q) (X J) := by
  intro d hd
  have t := ((tendsto_const_nhds (x := 4*|J|)).div_atTop size_atTop).div_const (gain J)
  rw [zero_div] at t
  filter_upwards [t.eventually_lt_const hd] with n hn a b h
  exact (step_bound H q h).trans hn.le

theorem Law.fair (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    {θ : ℝ} (ht : θ ∈ Set.Ioo (P J+gain J*x) (P J+gain J))
    {q : ℕ → ℝ} (hq : Peaks.Half (covers J) θ q) :
    ∀ᶠ n in atTop, (covers J n).eventMass (q n) (above (X J n) y) ∈
      Set.Icc (1/4:ℝ) (3/4) := by
  have ha := H.count.ha
  have hu : P J+gain J*y ∈ Set.Ioo (P J+gain J*x) (P J+gain J) :=
    ⟨by nlinarith [hy.1],by nlinarith [hy.2]⟩
  have lim := jump.peaks.logistic ht hq hu 0
  simp only [zero_div,add_zero,zero_mul,exp_zero] at lim
  filter_upwards [lim.eventually_const_lt (by norm_num : (1:ℝ)/4 < 1/(1+1)),
    lim.eventually_lt_const (by norm_num : (1:ℝ)/(1+1) < 3/4)] with n lo hi
  have e : above (X J n) y = (covers J n).region (Set.Ioi (P J+gain J*y)) := H.count.cut_eq y n
  rw [e]
  exact ⟨lo.le,hi.le⟩

theorem Law.masses (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    {θ : ℝ} (ht : θ ∈ Set.Ioo (P J+gain J*x) (P J+gain J))
    {q : ℕ → ℝ} (hq : Peaks.Half (covers J) θ q) :
    Both (μ J q) (X J) y := by
  intro ε he
  filter_upwards [(exp_decay he).eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    H.fair jump hy ht hq] with n small fair
  change _ ≤ (covers J n).eventMass (q n) _ ∧ _ ≤ (covers J n).eventMass (q n) _
  have tot := (covers J n).eventMass_add_compl (above (X J n) y) (q n)
  exact ⟨small.le.trans fair.1,by linarith [fair.2]⟩

/-- The cut defining the center is arbitrary. The slow exponent can be
taken arbitrarily close to the maximum of the entropy barrier. -/
theorem Law.rewiring (H : Law J) (jump : Jump J x)
    {θ : ℝ} (ht : θ ∈ Set.Ioo (P J+gain J*x) (P J+gain J)) :
    ∃ q : ℕ → ℝ, Peaks.Half (covers J) θ q ∧
      ∃ y ∈ Set.Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Set.Icc x 1) y ∧
        Slow (moves J q) (μ J q) (barrier x y) := by
  obtain ⟨q,hq⟩ := jump.peaks.centers ht
  obtain ⟨y,hy,pos,best⟩ := jump.worst
  exact ⟨q,hq,y,hy,pos,best,H.slow jump hy (fun _ => id)
    (stochastic J q) (fun n a => ((covers J n).prob_pos _ _).le)
    (fun n => (covers J n).sum_prob _) (stationary_moves J q)
    (fun n => tilt_dominated J n (q n)) (local_moves H q) (H.masses jump hy ht hq)⟩

end IsingGraphCovers.Tetrahedron
