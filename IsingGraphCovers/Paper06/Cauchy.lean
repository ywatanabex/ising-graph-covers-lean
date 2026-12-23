module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod

/-! Paper VI, short-time cycle limit: evaluation of the limiting exponent for one
transition matrix. The renewal limit itself is not assumed or proved here. -/

open MeasureTheory Set Real

namespace IsingGraphCovers.PaperVI

private noncomputable def kernel (s t : ℝ) : ℝ :=
  s * (exp (-s * t) - (Complex.exp ((-↑s + Complex.I) * ↑t)).re)

private theorem kernel_eq (s t : ℝ) :
    kernel s t = s * exp (-(t * s)) * (1 - cos t) := by
  simp [kernel, Complex.exp_re, mul_comm t s]
  ring

private theorem kernel_row {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi 0, kernel s t) = (1 + s ^ 2)⁻¹ := by
  have hz : (-(s : ℂ) + Complex.I).re < 0 := by simpa using hs
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  simp only [kernel, ← RCLike.re_to_complex]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0) hi.re,
    integral_re hi, integral_exp_mul_complex_Ioi hz, integral_exp_mul_Ioi (neg_lt_zero.mpr hs),
    RCLike.re_to_complex]
  simp [Complex.div_re, Complex.normSq_apply, ← sq, add_comm (s ^ 2) 1]
  field_simp
  ring

private theorem kernel_column {t : ℝ} (ht : 0 < t) :
    (∫ s in Ioi 0, kernel s t) = (1 - cos t) / t ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ht
  have hg : Gamma 2 = 1 := by simp
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hg, Real.rpow_two] at h
  simp only [Real.rpow_one, mul_one] at h
  simp_rw [kernel_eq, integral_mul_const, h]
  ring

private theorem unit_integral :
    (∫ t : ℝ in Ioi 0, (1 - cos t) / t ^ 2) = π / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hi : Integrable (Function.uncurry kernel) (μ.prod μ) := by
    refine (integrable_prod_iff (by
      apply Continuous.aestronglyMeasurable
      change Continuous (fun p : ℝ × ℝ => kernel p.1 p.2)
      simp only [kernel_eq]
      fun_prop)).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with s hs
      have hz : (-(s : ℂ) + Complex.I).re < 0 := by simpa using (show 0 < s from hs)
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (show 0 < s from hs)) 0).sub
        (integrableOn_exp_mul_complex_Ioi hz 0).re).const_mul s
    · refine (integrable_inv_one_add_sq.integrableOn (s := Ioi 0)).congr ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with s hs
      change (1 + s ^ 2)⁻¹ = ∫ t in Ioi 0, ‖kernel s t‖
      rw [← kernel_row hs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.norm_of_nonneg]
      rw [kernel_eq]
      exact mul_nonneg (mul_nonneg (le_of_lt hs) (exp_pos _).le) (sub_nonneg.mpr (cos_le_one _))
  calc
    _ = ∫ t in Ioi 0, ∫ s in Ioi 0, kernel s t :=
      setIntegral_congr_fun measurableSet_Ioi fun _ ht => (kernel_column ht).symm
    _ = ∫ s in Ioi 0, ∫ t in Ioi 0, kernel s t := (integral_integral_swap hi).symm
    _ = ∫ s : ℝ in Ioi 0, (1 + s ^ 2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hs => kernel_row hs
    _ = _ := by rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]

public section

/-- The half-line integral in the symmetric Cauchy exponent. -/
theorem integral_one_sub_cos_div_sq (x : ℝ) :
    (∫ t : ℝ in Ioi 0, (1 - cos (x * t)) / t ^ 2) = π / 2 * |x| := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := abs_pos.mpr hx
  calc
    _ = ∫ t : ℝ in Ioi 0, |x| ^ 2 * ((1 - cos (|x| * t)) / (|x| * t) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hc : cos (|x| * t) = cos (x * t) := by
        rw [← abs_of_pos (show 0 < t from ht), ← abs_mul, cos_abs, abs_of_pos (show 0 < t from ht)]
      rw [hc, mul_pow]
      field_simp
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi
        (fun u => (1 - cos u) / u ^ 2) 0 hp, mul_zero, unit_integral, smul_eq_mul]
      field_simp

/-- Change of variables `t = exp (-y)`, including the Jacobian. -/
theorem integral_exp_one_sub_cos_eq (x : ℝ) :
    (∫ y : ℝ, exp y * (1 - cos (x * exp (-y)))) =
      ∫ t : ℝ in Ioi 0, (1 - cos (x * t)) / t ^ 2 := by
  rw [← range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul
    (f' := exp) MeasurableSet.univ (fun y _ => (hasDerivAt_exp y).hasDerivWithinAt)
    exp_injective.injOn, setIntegral_univ, ← integral_neg_eq_self
      (fun y : ℝ => exp y * (1 - cos (x * exp (-y))))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [neg_neg, exp_neg, abs_of_pos (exp_pos y), smul_eq_mul]
  field_simp

/-- Absolute integrability, including the zero-frequency case. -/
theorem integrable_exp_one_sub_cos (x : ℝ) :
    Integrable (fun y : ℝ => exp y * (1 - cos (x * exp (-y)))) := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hn
  have h := integral_exp_one_sub_cos_eq x
  rw [integral_undef hn, integral_one_sub_cos_div_sq] at h
  exact (by positivity : 0 < π / 2 * |x|).ne h

/-- Joint exponent for a finite family with the same transition matrix.
`r` and `g` denote the stationary averages; only `r ≥ 0` and `α > 0` are needed. -/
theorem cycle_cauchy_exponent {ι : Type*} (S : Finset ι) (θ g : ι → ℝ)
    {r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α) :
    r / α * (∫ y : ℝ, exp y *
      (1 - cos (((∑ i ∈ S, θ i * g i) / α) * exp (-y)))) =
      |∑ i ∈ S, θ i * (π * r * g i / (2 * α ^ 2))| := by
  rw [integral_exp_one_sub_cos_eq, integral_one_sub_cos_div_sq, abs_div, abs_of_pos hα]
  have he : (∑ i ∈ S, θ i * (π * r * g i / (2 * α ^ 2))) =
      π * r / (2 * α ^ 2) * ∑ i ∈ S, θ i * g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * r / (2 * α ^ 2))]
  ring

/-- One coordinate: the scale multiplying `|θ|` is `π r g / (2 α²)`. -/
theorem cycle_cauchy_scale (θ : ℝ) {g r α : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hα : 0 < α) :
    r / α * (∫ y : ℝ, exp y * (1 - cos ((θ * g / α) * exp (-y)))) =
      π * r * g / (2 * α ^ 2) * |θ| := by
  simpa only [Finset.sum_singleton, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ π * r * g / (2 * α ^ 2)), mul_comm |θ|] using
    cycle_cauchy_exponent {()} (fun _ => θ) (fun _ => g) hr hα

end

end IsingGraphCovers.PaperVI
