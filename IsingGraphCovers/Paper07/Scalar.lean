module

public import IsingGraphCovers.Paper07.Core
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Scalar estimates in the doubled log coordinates of Paper VII. -/
namespace IsingGraphCovers.PaperVII
open Real Set

public theorem gain_exp (J : ℝ) : gain (exp (2 * J)) = |tanh J| := by
  have h : tanh J = (exp (2 * J) - 1) / (exp (2 * J) + 1) := by
    rw [tanh_eq, exp_neg, two_mul, exp_add]
    field_simp
  rw [h, abs_div, abs_of_pos (show 0 < exp (2 * J) + 1 by positivity)]
  rfl

public theorem abs_update_le {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |update a x| ≤ |log a| := by
  have hp := exp_pos x
  have hd : 0 < exp x + a := by positivity
  have hr : 0 < (a * exp x + 1) / (exp x + a) := by positivity
  have h₁ : (a * exp x + 1) / (exp x + a) ≤ exp |log a| := by
    apply (div_le_iff₀ hd).2
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hp.le) ?_
    · simpa [exp_log ha] using exp_le_exp.mpr (le_abs_self (log a))
    · rw [← div_le_iff₀ ha, one_div]
      simpa [exp_neg, exp_log ha] using exp_le_exp.mpr (neg_le_abs (log a))
  have h₂ : exp (-|log a|) ≤ (a * exp x + 1) / (exp x + a) := by
    apply (le_div_iff₀ hd).2
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ hp.le) ?_
    · simpa [exp_log ha] using exp_le_exp.mpr (neg_abs_le (log a))
    · rw [← le_div_iff₀ ha, one_div]
      simpa [exp_neg, exp_log ha] using exp_le_exp.mpr (neg_le_neg (le_abs_self (log a)))
  exact abs_le.mpr ⟨(le_log_iff_exp_le hr).mpr h₂, (log_le_iff_le_exp hr).mpr h₁⟩

public theorem hasDerivAt_update {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (update a) (sinh (log a) / (cosh (log a) + cosh x)) x := by
  have hd : exp x + a ≠ 0 := by positivity
  have hr : (a * exp x + 1) / (exp x + a) ≠ 0 := by positivity
  have h := ((((hasDerivAt_exp x).const_mul a).add_const 1).div
    ((hasDerivAt_exp x).add_const a) hd).log hr
  convert h using 1
  · rfl
  simp only [Pi.div_apply]
  rw [sinh_eq, cosh_eq, cosh_eq, exp_neg, exp_neg, exp_log ha]
  field_simp
  ring

private theorem update_bound {a r x y : ℝ} (ha : 0 < a) {s : Set ℝ} (hs : Convex ℝ s)
    (hx : x ∈ s) (hy : y ∈ s) (hr : ∀ z ∈ s, |r| ≤ |z|) :
    |update a x - update a y| ≤ |sinh (log a)| / (cosh (log a) + cosh r) * |x-y| := by
  simp only [← Real.norm_eq_abs] at ⊢
  apply hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_update ha z).hasDerivWithinAt) _ hy hx
  intro z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (add_pos (cosh_pos _) (cosh_pos _))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (add_pos (cosh_pos _) (cosh_pos _))
    (add_le_add_right (cosh_le_cosh.mpr (hr z hz)) _)

/-- Absolute derivative in doubled log coordinates. -/
@[expose] public noncomputable def updateSlope (a x : ℝ) :=
  |sinh (log a)| / (cosh (log a) + cosh x)

public theorem updateSlope_mono {x y : ℝ} (a : ℝ) (h : |x| ≤ |y|) :
    updateSlope a y ≤ updateSlope a x :=
  div_le_div_of_nonneg_left (abs_nonneg _) (add_pos (cosh_pos _) (cosh_pos _))
    (add_le_add_right (cosh_le_cosh.mpr h) _)

public theorem updateSlope_zero {a : ℝ} (ha : 0 < a) : updateSlope a 0 = gain a := by
  have h : sinh (log a) / (cosh (log a) + cosh 0) = (a - 1) / (a + 1) := by
    rw [cosh_zero, sinh_eq, cosh_eq, exp_neg, exp_log ha]
    field_simp
    ring
  have he := congrArg abs h
  rw [abs_div, abs_div, abs_of_pos (add_pos (cosh_pos _) (cosh_pos _)),
    abs_of_pos (show 0 < a + 1 by positivity)] at he
  exact he

public theorem updateSlope_le_gain {a : ℝ} (ha : 0 < a) (x : ℝ) :
    updateSlope a x ≤ gain a :=
  (updateSlope_mono a (show |(0:ℝ)| ≤ |x| by simp)).trans_eq (updateSlope_zero ha)

public theorem update_lipschitz {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |update a x - update a y| ≤ gain a * |x-y| := by
  rw [← updateSlope_zero ha]
  unfold updateSlope
  exact update_bound ha convex_univ (mem_univ x) (mem_univ y) (by simp)

public theorem update_lipschitz_strong {J L x y : ℝ} (hL : |J| < L)
    (h : (2 * (L - |J|) ≤ x ∧ 2 * (L - |J|) ≤ y) ∨
      (x ≤ -(2 * (L - |J|)) ∧ y ≤ -(2 * (L - |J|)))) :
    |update (exp (2 * J)) x - update (exp (2 * J)) y| ≤
      sinh (2 * |J|) / (cosh (2 * |J|) + cosh (2 * (L - |J|))) * |x-y| := by
  let r := 2 * (L - |J|)
  have hr : 0 < r := mul_pos (by norm_num) (sub_pos.mpr hL)
  have he : 2 * |J| = |2 * J| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he, ← abs_sinh, cosh_abs]
  suffices ∃ s : Set ℝ, Convex ℝ s ∧ x ∈ s ∧ y ∈ s ∧ ∀ z ∈ s, |r| ≤ |z| by
    obtain ⟨s, hs, hx, hy, hz⟩ := this
    simpa only [log_exp] using update_bound (exp_pos (2 * J)) hs hx hy hz
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨Ici r, convex_Ici _, hx, hy, fun z hz =>
      (abs_of_pos hr).le.trans ((mem_Ici.mp hz).trans (le_abs_self z))⟩
  · exact ⟨Iic (-r), convex_Iic _, hx, hy, fun z hz =>
      (abs_of_pos hr).le.trans ((le_neg.mpr (mem_Iic.mp hz)).trans (neg_le_abs z))⟩

end IsingGraphCovers.PaperVII
