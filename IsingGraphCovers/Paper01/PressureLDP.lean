module
public import IsingGraphCovers.Paper01.LowBranch

/-! Part I, Theorem A(b) for the pressure. We use exponential bounds
rather than logarithms of possibly vanishing event probabilities. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Real Metric
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)]

/-- With support in [0,1], the upper bound for every lower bound b on
the rate on a set and the lower bound at each point of an open set.
The upper estimate here also holds for nonclosed sets. -/
structure PressureLDP (B : ∀ n, Ensemble (n+1) (X n)) (u : ∀ n, X n → ℝ)
    (q speed : ℕ → ℝ) (I : ℝ → ℝ) : Prop where
  support : ∀ n i, u n i ∈ Icc (0:ℝ) 1
  grows : Tendsto speed atTop atTop
  upper : ∀ S : Set ℝ, ∀ b : ℝ, (∀ x ∈ S, x ∈ Icc (0:ℝ) 1 → b ≤ I x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ T : Finset (X n), (∀ i ∈ T, u n i ∈ S) →
      (B n).eventMass (q n) T ≤ exp (speed n * (-b+ε))
  lower : ∀ S : Set ℝ, IsOpen S → ∀ x ∈ S, x ∈ Icc (0:ℝ) 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ T : Finset (X n), (∀ i, u n i ∈ S → i ∈ T) →
      exp (speed n * (-I x-ε)) ≤ (B n).eventMass (q n) T

variable [∀ n, Nonempty (X n)] {B : ∀ n, Ensemble (n+1) (X n)}
  {r a pB : ℝ} {u : ∀ n, X n → ℝ}

namespace Count

omit [∀ n, Nonempty (X n)] in
private theorem band_open {S : Set ℝ} (ho : IsOpen S) {x : ℝ} (hx : x ∈ S) :
    ∀ᶠ n in atTop, ∀ i ∈ band u n x, u n i ∈ S := by
  obtain ⟨δ,hd,hs⟩ := Metric.isOpen_iff.mp ho _ hx
  filter_upwards [width_vanish.eventually_lt_const hd] with n hn i hi
  apply hs
  rw [mem_ball,Real.dist_eq]
  exact lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hn

/-- Leading scale, with no tilt. -/
theorem untilted (H : Count B r a pB u) :
    PressureLDP B u (fun _ => 0) (fun n => size n * log (size n)) (fun x => r*x) := by
  have ht := tendsto_log_atTop.comp size_atTop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1)
    (continuous_rate r 0).continuousOn
  have large (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, C+2 ≤ log (size n) * ε := by
    exact (ht.atTop_mul_const he).eventually (eventually_ge_atTop _)
  refine ⟨H.unit,size_atTop.atTop_mul_atTop₀ ht,?_,?_⟩
  · intro S b h ε he
    filter_upwards [H.localCount 1 one_pos,mesh_fits,grid_cost one_pos,
      large ε he,size_atTop.eventually (eventually_gt_atTop 1)] with n hn hw hc hl hm T hT
    have hs := size_pos n
    refine (grid_bound (B n) 0 (u n) (H.unit n) T hw
      (exp_pos (size n * (C+1 - log (size n)*b))).le ?_).trans ?_
    · intro i hi
      apply (hn _ (H.unit n i)).2.trans
      rw [exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ hs.le
      have hi' : |Rate.rate r 0 (u n i)| ≤ C := hC _ (H.unit n i)
      unfold baseScore
      linarith [(abs_le.mp hi').2,mul_le_mul_of_nonneg_left
        (h _ (hT i hi) (H.unit n i)) (log_pos hm).le]
    · apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hl hs.le]
  · intro S ho x hx hy ε he
    filter_upwards [H.localCount 1 one_pos,band_open (u := u) ho hx,large ε he]
      with n hn hu hl T hT
    have hc : |Rate.rate r 0 x| ≤ C := hC _ hy
    refine le_trans ?_ (le_trans (hn _ hy).1 ?_)
    · rw [exp_le_exp]
      unfold baseScore
      linarith [mul_le_mul_of_nonneg_left hl (size_pos n).le,
        mul_le_mul_of_nonneg_left (abs_le.mp hc).1 (size_pos n).le, size_pos n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => hT i (hu i hi))
      (fun i _ _ => ((B n).prob_pos ..).le)

/-- The local pressure LDP at a fixed offset. -/
theorem fixed_offset (H : Count B r a pB u) (k : ℝ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (best : ∀ x ∈ Icc (0:ℝ) 1, Rate.rate r k x ≤ Rate.rate r k y) :
    PressureLDP B u (tilt r a k) size (fun x => Rate.rate r k y - Rate.rate r k x) := by
  refine ⟨H.unit,size_atTop,?_,?_⟩
  · intro S b h ε he
    filter_upwards [H.compare_set k he] with n hn T hT
    apply (hn y hy T (-b) ?_).trans
    · exact mul_le_of_le_one_right (exp_pos _).le ((B n).eventMass_le_one ..)
    intro i hi
    linarith [h _ (hT i hi) (H.unit n i)]
  · intro S ho x hx hx' ε he
    filter_upwards [H.compare_set k he,band_open (u := u) ho hx] with n hn hu T hT
    have h := hn x hx' Finset.univ (Rate.rate r k y - Rate.rate r k x)
      fun i _ => sub_le_sub (best _ (H.unit n i)) le_rfl
    rw [mass_univ,mul_comm (exp _)] at h
    rw [show -(Rate.rate r k y - Rate.rate r k x)-ε =
        -(Rate.rate r k y - Rate.rate r k x+ε) by ring,mul_neg,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => hT i (hu i hi))
      (fun i _ _ => ((B n).prob_pos ..).le)


/-- Uniform variation estimate on all finite events. -/
theorem perturb (H : Count B r a pB u) (n : ℕ) (T : Finset (X n)) (q v : ℝ) :
    (B n).eventMass q T ≤ exp (size n * (|q-v| * a)) * (B n).eventMass v T := by
  have h := (B n).ratio T Finset.univ v q (|q-v| * a) (by
    intro i _ j _
    apply (le_abs_self _).trans
    rw [abs_mul,H.pressure,H.pressure,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_pos H.ha]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_of_le_one_right H.ha.le
    rw [abs_le]
    constructor <;> linarith [(H.unit n i).1,(H.unit n i).2,(H.unit n j).1,(H.unit n j).2])
  simpa only [mass_univ,mul_one,size] using h

/-- Second scale for any convergent real offset sequence. The point
maximizing g_y is not assumed to be unique. -/
theorem moving_offset (H : Count B r a pB u) {v : ℕ → ℝ} {y : ℝ}
    (hv : Tendsto v atTop (𝓝 y)) :
    ∃ z ∈ Icc (0:ℝ) 1, (∀ x ∈ Icc (0:ℝ) 1, Rate.rate r (a*y) x ≤ Rate.rate r (a*y) z) ∧
      PressureLDP B u (fun n => r/a * log (size n) + v n) size
        (fun x => Rate.rate r (a*y) z - Rate.rate r (a*y) x) := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_rate r (a*y)).continuousOn
  have fixed := H.fixed_offset (a*y) hz hm
  let q := fun n => r/a * log (size n) + v n
  let c := tilt r a (a*y)
  have err : Tendsto (fun n => |q n-c n| * a) atTop (𝓝 0) := by
    have t := ((hv.sub_const y).abs.mul_const a)
    rw [sub_self,abs_zero,zero_mul] at t
    have eq (n : ℕ) : q n - c n = v n - y := by
      unfold q c tilt
      have ha := H.ha.ne'
      field_simp
      ring
    simp_rw [eq]
    exact t
  refine ⟨z,hz,hm,H.unit,size_atTop,?_,?_⟩
  · intro S b h ε he
    filter_upwards [fixed.upper S b h _ (half_pos he),err.eventually_lt_const (half_pos he)]
      with n hn en T hT
    apply (H.perturb n T (q n) (c n)).trans
    apply (mul_le_mul_of_nonneg_left (hn T hT) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (size_pos n).le
  · intro S ho x hx hx' ε he
    filter_upwards [fixed.lower S ho x hx hx' _ (half_pos he),
      err.eventually_lt_const (half_pos he)] with n hn en T hT
    have h := (hn T hT).trans (H.perturb n T (c n) (q n))
    apply le_of_mul_le_mul_left _ (exp_pos (size n * (|c n-q n| * a)))
    apply le_trans _ h
    rw [← exp_add,exp_le_exp,← mul_add,abs_sub_comm (c n)]
    exact mul_le_mul_of_nonneg_left (by linarith) (size_pos n).le

end Count
end IsingGraphCovers.Ensemble
