module

public import IsingGraphCovers.Paper06.Limits
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Probability.Distributions.Cauchy

/-! Identify the target measure of §5 by Fourier inversion. Mathlib's
Fourier character contains `2π`, whereas `charFun` does not. -/
public noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped FourierTransform NNReal
namespace IsingGraphCovers.PaperVI

private def laplace (s x : ℝ) := Complex.exp ↑(-2*π*s*|x|)

private theorem laplace_int {s : ℝ} (hs : 0 < s) : Integrable (laplace s) := by
  have h : Integrable (fun x : ℝ => exp (-2*π*s*|x|)) := by
    apply Integrable.of_integral_ne_zero
    have hn : -2*π*s < 0 := by nlinarith [mul_pos pi_pos hs]
    rw [integral_comp_abs (f := fun y => exp (-2*π*s*y)), integral_exp_mul_Ioi hn]
    simp [hs.ne']
  exact h.mono' (by unfold laplace; fun_prop)
    (Eventually.of_forall fun x => by simp [laplace,Complex.norm_exp])

private theorem half_transform {s : ℝ} (hs : 0 < s) (w : ℝ) :
    (∫ x : ℝ in Ioi 0, Complex.exp (↑(-2*π*(w*x)) * Complex.I) * laplace s x) =
      -1 / ((-2*π:ℂ)*(s + w*Complex.I)) := by
  let a : ℂ := -2*π*(s+w*Complex.I)
  have ha : a.re < 0 := by
    simp [a]
    have := pi_pos
    nlinarith [mul_pos pi_pos hs]
  trans ∫ x : ℝ in Ioi 0, Complex.exp (a * x)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp [laplace,a]
    rw [abs_of_pos (show 0 < x from hx),← Complex.exp_add]
    push_cast
    congr 1; ring
  · rw [integral_exp_mul_complex_Ioi ha]
    simp [a]

private theorem laplace_transform {s : ℝ≥0} (hs : s ≠ 0) :
    𝓕 (laplace s) = fun x : ℝ => (cauchyPDFReal 0 s x : ℂ) := by
  have hp : 0 < (s:ℝ) := by positivity
  funext w
  let f (w x : ℝ) := Complex.exp (↑(-2*π*(w*x)) * Complex.I) * laplace s x
  have hi : Integrable (f w) := by
    refine (laplace_int hp).norm.mono' (by unfold f laplace; fun_prop) ?_
    exact Eventually.of_forall fun x => by
      unfold f
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have hneg : (∫ x in Iic (0:ℝ), f w x) = ∫ x in Ioi (0:ℝ), f (-w) x := by
    have h := integral_comp_neg_Ioi 0 (f w)
    rw [neg_zero] at h
    rw [← h]
    simp [f,laplace]
  rw [Real.fourier_eq']
  simp only [Real.inner_apply,smul_eq_mul,mul_comm _ w]
  change (∫ x, f w x) = _
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,hneg]
  unfold f
  rw [half_transform hp,half_transform hp,cauchyPDFReal_def,sub_zero]
  push_cast
  have h₁ : (s:ℂ) + w*Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [hs] at this
  have h₂ : (s:ℂ) - (w:ℂ)*Complex.I ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [hs] at this
  have h₃ : (w:ℂ)^2 + (s:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < w^2+(s:ℝ)^2 by positivity).ne'
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [neg_mul (w:ℂ),← sub_eq_add_neg]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centered_cauchy_cf (s : ℝ≥0) (t : ℝ) :
    charFun (cauchyMeasure 0 s) t = Complex.exp (-(((s:ℝ)*|t| : ℝ) : ℂ)) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht := laplace_transform hs
  have hi : Integrable (𝓕 (laplace s)) := by
    rw [ht]
    exact (integrable_cauchyPDFReal 0).ofReal
  have he := congrFun (Continuous.fourierInv_fourier_eq
    (show Continuous (laplace s) by unfold laplace; fun_prop)
    (laplace_int (by positivity)) hi) (t/(2*π))
  rw [ht,Real.fourierInv_eq'] at he
  rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ hs,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (Eventually.of_forall fun x => by simp [cauchyPDF_def])]
  have h : laplace s (t/(2*π)) = Complex.exp (-(((s:ℝ)*|t| : ℝ) : ℂ)) := by
    unfold laplace
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*π),← Complex.ofReal_neg]
    congr 2
    field_simp
  rw [← h,← he]
  apply integral_congr_ae
  filter_upwards with x
  rw [cauchyPDF_def,ENNReal.toReal_ofReal (cauchyPDF_pos _ hs _).le,
    Complex.real_smul,smul_eq_mul,mul_comm,Real.inner_apply,
    show 2*π*(x*(t/(2*π))) = t*x by field_simp,Complex.ofReal_mul]

def centeredCauchy (s : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨cauchyMeasure 0 s, inferInstance⟩

theorem cauchy_symmetric (s : ℝ≥0) :
    (cauchyMeasure 0 s).map Neg.neg = cauchyMeasure 0 s := by
  apply Measure.ext_of_charFun
  funext t
  rw [show (Neg.neg : ℝ → ℝ) = (-1 * ·) by ext; ring,
    charFun_map_mul,centered_cauchy_cf,centered_cauchy_cf]
  simp

theorem cauchy_limit {μ : ℕ → ProbabilityMeasure ℝ} {E : ℕ → ℝ → ℝ} {g r α : ℝ}
    (hg : 0 ≤ g) (hr : 0 ≤ r) (hα : 0 < α)
    (hc : ∀ n t, charFun (μ n : Measure ℝ) t = Complex.exp (-(E n t : ℂ)))
    (he : ∀ t, Tendsto (fun n => E n t) atTop
      (𝓝 (r/α * ∫ y : ℝ, exp y * (1 - cos ((t*g/α)*exp (-y)))))) :
    Tendsto μ atTop (𝓝 (centeredCauchy ⟨π*r*g/(2*α^2),by positivity⟩)) :=
  cauchy_of_renewal hg hr hα hc he (centered_cauchy_cf ⟨π*r*g/(2*α^2),by positivity⟩)

theorem cauchy_sign_limits {μ : ℕ → ProbabilityMeasure ℝ} {s : ℝ≥0}
    (hs : s ≠ 0) (hw : Tendsto μ atTop (𝓝 (centeredCauchy s))) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Ioi 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (μ n : Measure ℝ).real (Iio 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (μ n : Measure ℝ).real {0}) atTop (𝓝 0) := by
  apply lattice_sign_limits hw (cauchy_symmetric s)
  change cauchyMeasure 0 s {0} = 0
  rw [cauchyMeasure_of_scale_ne_zero _ hs]
  exact withDensity_absolutelyContinuous volume (cauchyPDF 0 s) (measure_singleton _)

end IsingGraphCovers.PaperVI
