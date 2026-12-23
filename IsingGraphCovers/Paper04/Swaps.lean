module
public import IsingGraphCovers.Paper04.Replicas
public import IsingGraphCovers.Paper04.Rewiring

/-! Product tilts with subexponentially many replicas and arbitrary swaps. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Chain Filter Finset Replicas
open scoped Classical Topology
variable {J x y : ℝ} {r : ℕ → ℕ}

abbrev Copies (r : ℕ → ℕ) (n : ℕ) := Fin (r n) → States n

def joint (J : ℝ) (orders : ∀ n, Fin (r n) → ℝ) (n : ℕ) :=
  law fun i => (covers J n).prob (orders n i)

def Subexponential (r : ℕ → ℕ) :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, (r n : ℝ) ≤ exp (size n*ε)

def Swaps (J : ℝ) (K : ∀ n, Copies r n → Copies r n → ℝ) :=
  ∀ d > (0:ℝ), ∀ᶠ n in atTop, ∀ w v, 0 < K n w v →
    ∃ e : Equiv.Perm (Fin (r n)), ∀ i, |X J n (w i) - X J n (v (e i))| ≤ d

/-- A single coordinate with probabilities between one quarter and three
quarters suffices. The distinguished coordinate may change with the size. -/
theorem Law.swaps (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    (hr : Subexponential r) (orders : ∀ n, Fin (r n) → ℝ)
    {K : ∀ n, Copies r n → Copies r n → ℝ}
    (hK : ∀ n, Stochastic (K n)) (stat : ∀ n, Stationary (K n) (joint J orders n))
    (step : Swaps J K)
    (fair : ∀ᶠ n in atTop, ∃ j, (covers J n).eventMass (orders n j) (above (X J n) y) ∈
      Set.Icc (1/4:ℝ) (3/4)) :
    Slow K (joint J orders) (barrier x y) := by
  intro b hb
  obtain ⟨c,bc,hc⟩ := exists_between hb
  obtain ⟨d,hd,bd⟩ := H.suppression jump hy hc
  let ε := (c-b)/2
  have he : 0 < ε := by unfold ε; linarith
  filter_upwards [hr ε he,step d hd,bd,fair,
    (exp_decay he).eventually_lt_const (show (0:ℝ) < 1/16 by norm_num)]
      with n hcount localStep hprob hf small k hk
  obtain ⟨j,hj⟩ := hf
  let p := fun i => (covers J n).prob (orders n i)
  have pos (i a) : 0 ≤ p i a := ((covers J n).prob_pos _ _).le
  have one (i) : ∑ a, p i a = 1 := (covers J n).sum_prob _
  obtain ⟨hi,lo⟩ := balanced (u := X J n) (y := y) pos one j hj
  let B := slab J y d n
  refine cut (hK n) (positive pos) (total one) (stat n) _ (by norm_num : (0:ℝ) < 1/4)
    hi lo (touched (Fin (r n)) B) ?_ ?_
  · intro w v h out
    obtain ⟨e,he⟩ := localStep w v h
    rw [invariant (u := X J n) (y := y) e he out]
  have u := union_bound (B := B) pos one (fun i => hprob (orders n i))
  rw [Fintype.card_fin] at u
  have t := u.trans (mul_le_mul_of_nonneg_right hcount (exp_pos _).le)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul hk t
    (sum_nonneg fun w _ => positive pos w) (exp_pos _).le) (by norm_num)) ?_
  rw [← exp_add,← exp_add,show size n*b+(size n*ε+size n*(-c)) = size n*(-ε) by
    unfold ε; ring]
  linarith

/-- At a pressure median the same centered coordinate works at every interior
cut, including a maximizer of the barrier. -/
theorem Law.slow_swaps (H : Law J) (jump : Jump J x) (hr : Subexponential r)
    (orders : ∀ n, Fin (r n) → ℝ) (j : ∀ n, Fin (r n))
    {θ : ℝ} (ht : θ ∈ Set.Ioo (P J+gain J*x) (P J+gain J))
    (hq : Peaks.Half (covers J) θ (fun n => orders n (j n)))
    {K : ∀ n, Copies r n → Copies r n → ℝ}
    (hK : ∀ n, Stochastic (K n)) (stat : ∀ n, Stationary (K n) (joint J orders n))
    (step : Swaps J K) :
    ∃ y ∈ Set.Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Set.Icc x 1) y ∧
      Slow K (joint J orders) (barrier x y) := by
  obtain ⟨z,hz,hp,max⟩ := jump.worst
  refine ⟨z,hz,hp,max,H.swaps jump hz hr orders hK stat step ?_⟩
  filter_upwards [H.fair jump hz ht hq] with n hn
  exact ⟨j n,hn⟩

end IsingGraphCovers.Tetrahedron
