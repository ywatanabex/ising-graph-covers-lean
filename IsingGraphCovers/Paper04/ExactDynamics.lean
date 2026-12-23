module
public import IsingGraphCovers.Paper04.Swaps
public import IsingGraphCovers.Paper04.ExactWindow

/-! Slow dynamics at the finite all-tetrahedral median. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Chain Filter Finset
open scoped Classical Topology
variable {J x y : ℝ} {q : ℕ → ℝ} {r : ℕ → ℕ}

theorem Endpoint.fair (H : Endpoint J) (jump : Jump J x) (hq : Exact J q)
    (hy : y ∈ Set.Ioo x 1) :
    ∀ᶠ n in atTop, (covers J n).eventMass (q n) (above (X J n) y) ∈
      Set.Icc (1/4:ℝ) (3/4) := by
  have ha := H.count.ha
  have hu : P J+gain J*y ∈ Set.Ioo (P J+gain J*x) (P J+gain J) :=
    ⟨by nlinarith [hy.1],by nlinarith [hy.2]⟩
  have lim := H.pressure_window (u := q) (s := 0) jump hq (by simp) hu
  simp only [profile,zero_mul,exp_zero] at lim
  filter_upwards [lim.eventually_const_lt (by norm_num : (1:ℝ)/4 < 1/(1+1)),
    lim.eventually_lt_const (by norm_num : (1:ℝ)/(1+1) < 3/4)] with n lo hi
  have e : above (X J n) y = (covers J n).region (Set.Ioi (P J+gain J*y)) := H.count.cut_eq y n
  rw [e]
  exact ⟨lo.le,hi.le⟩

theorem Endpoint.rewiring (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) :
    ∃ y ∈ Set.Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Set.Icc x 1) y ∧
      Slow (moves J q) (μ J q) (barrier x y) := by
  obtain ⟨y,hy,pos,best⟩ := jump.worst
  refine ⟨y,hy,pos,best,H.toLaw.slow jump hy (fun _ => id)
    (stochastic J q) (fun n a => ((covers J n).prob_pos _ _).le)
    (fun n => (covers J n).sum_prob _) (stationary_moves J q)
    (fun n => tilt_dominated J n (q n)) (local_moves H.toLaw q) ?_⟩
  intro ε he
  filter_upwards [(exp_decay he).eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    H.fair jump hq hy] with n small fair
  change _ ≤ (covers J n).eventMass (q n) (above (X J n) y) ∧
    _ ≤ (covers J n).eventMass (q n) (above (X J n) y)ᶜ
  have tot := (covers J n).eventMass_add_compl (above (X J n) y) (q n)
  exact ⟨small.le.trans fair.1,by linarith [fair.2]⟩

theorem Endpoint.slow_swaps (H : Endpoint J) (jump : Jump J x) (hr : Subexponential r)
    (orders : ∀ n, Fin (r n) → ℝ) (j : ∀ n, Fin (r n))
    (hq : Exact J (fun n => orders n (j n)))
    {K : ∀ n, Copies r n → Copies r n → ℝ}
    (hK : ∀ n, Stochastic (K n)) (stat : ∀ n, Stationary (K n) (joint J orders n))
    (step : Swaps J K) :
    ∃ y ∈ Set.Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Set.Icc x 1) y ∧
      Slow K (joint J orders) (barrier x y) := by
  obtain ⟨z,hz,hp,max⟩ := jump.worst
  refine ⟨z,hz,hp,max,H.toLaw.swaps jump hz hr orders hK stat step ?_⟩
  filter_upwards [H.fair jump hq hz] with n hn
  exact ⟨j n,hn⟩

end IsingGraphCovers.Tetrahedron
