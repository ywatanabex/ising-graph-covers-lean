module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Paper V: the unnormalized quartic integral and its moments. -/
public section
noncomputable section
open MeasureTheory Filter Topology
namespace IsingGraphCovers.PaperV

@[expose] def quarticIntegral (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(x : ℂ)^4 + z * (x : ℂ)^2)

private def kernel (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)^n * Complex.exp (-(x : ℂ)^4 + z * (x : ℂ)^2)

private def majorant (n : ℕ) (R x : ℝ) : ℝ :=
  Real.exp (1 + R^2) * (|x|^n * Real.exp (-1 * x^2))

private lemma majorant_int (n : ℕ) (R : ℝ) : Integrable (majorant n R) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num)
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  unfold majorant
  simpa [Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    using h.abs.const_mul (Real.exp (1 + R^2))

private lemma kernel_bound (n : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (x : ℝ) :
    ‖kernel n z x‖ ≤ majorant n R x := by
  have h : -x^4 + z.re * x^2 ≤ 1 + R^2 + -1 * x^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (z.re_le_norm.trans hz) (sq_nonneg x),
      sq_nonneg (2*x^2 - (R+1)), sq_nonneg (R-1)]
  simp only [kernel, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp, ← Complex.ofReal_pow, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity : 0 ≤ |x|^n)).trans ?_
  rw [Real.exp_add (1 + R^2)]
  unfold majorant
  exact le_of_eq (by ring)

private lemma kernel_int (n : ℕ) (z : ℂ) : Integrable (kernel n z) :=
  (majorant_int n ‖z‖).mono' (by unfold kernel; fun_prop)
    (Eventually.of_forall (kernel_bound n le_rfl))

private def moment (n : ℕ) (z : ℂ) := ∫ x : ℝ, kernel n z x

private lemma moment_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (moment n) (moment (n+2) z) z := by
  have hs : {w : ℂ | ‖w‖ < ‖z‖ + 1} ∈ 𝓝 z :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel n)
    (F' := kernel (n+2)) hs (Eventually.of_forall fun w => (kernel_int n w).aestronglyMeasurable)
    (kernel_int n z) (kernel_int (n+2) z).aestronglyMeasurable ?_
    (majorant_int (n+2) (‖z‖+1)) ?_).2
  · exact Eventually.of_forall fun x w hw => kernel_bound _ (le_of_lt hw) x
  · filter_upwards with x w _
    unfold kernel
    convert ((((hasDerivAt_id' w).mul_const ((x : ℂ)^2)).const_add
      (-(x : ℂ)^4)).cexp.const_mul ((x : ℂ)^n)) using 1
    ring

private lemma moment_zero : moment 0 = quarticIntegral := by
  funext z
  simp [moment, kernel, quarticIntegral]

theorem quarticIntegral_differentiable : Differentiable ℂ quarticIntegral := by
  rw [← moment_zero]
  exact fun z => (moment_deriv 0 z).differentiableAt

theorem quarticIntegral_ode (z : ℂ) :
    deriv (deriv quarticIntegral) z = (2*z*deriv quarticIntegral z + quarticIntegral z)/4 := by
  have hd (n : ℕ) : deriv (moment n) = moment (n+2) :=
    funext fun w => (moment_deriv n w).deriv
  rw [← moment_zero, hd, hd]
  have h₀ := kernel_int 0 z
  have h₂ := (kernel_int 2 z).const_mul (2*z)
  have h₄ := (kernel_int 4 z).const_mul (4 : ℂ)
  have h : ∀ x : ℝ, HasDerivAt (kernel 1 z)
      (2*z*kernel 2 z x + kernel 0 z x - 4*kernel 4 z x) x := by
    intro x
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    unfold kernel
    simp only [pow_one]
    convert hx.mul (((hx.pow 4).neg.add ((hx.pow 2).const_mul z)).cexp) using 1
    norm_num
    ring
  have hi := integral_eq_zero_of_hasDerivAt_of_integrable h ((h₂.add h₀).sub h₄) (kernel_int 1 z)
  have hs : Integrable (fun x => 2*z*kernel 2 z x + kernel 0 z x) := h₂.add h₀
  rw [integral_sub hs h₄, integral_add h₂ h₀, integral_const_mul,
    integral_const_mul] at hi
  change moment 4 z = (2*z*moment 2 z + moment 0 z)/4
  unfold moment
  linear_combination -hi / 4

theorem quarticIntegral_real_ne (t : ℝ) : quarticIntegral t ≠ 0 := by
  let f : ℝ → ℝ := fun x => Real.exp (-x^4 + t*x^2)
  have hf : Integrable f := by
    simpa [kernel, f, Complex.norm_exp, ← Complex.ofReal_pow] using (kernel_int 0 t).norm
  have hp : 0 < ∫ x, f x :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by unfold f; fun_prop) hf
      (fun x => (Real.exp_pos _).le) (Real.exp_pos _).ne'
  have he : quarticIntegral t = ((∫ x, f x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp [quarticIntegral, f, Complex.ofReal_exp]
  rw [he]
  exact_mod_cast hp.ne'

theorem quarticIntegral_zero_ne : quarticIntegral 0 ≠ 0 := by
  simpa using quarticIntegral_real_ne 0

theorem quarticIntegral_growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    ‖quarticIntegral z‖ ≤ Real.exp (C * (1 + ‖z‖^2)) := by
  let A := ∫ x : ℝ, Real.exp (-1 * x^2)
  refine ⟨1 + |A|, by positivity, fun z => ?_⟩
  rw [← moment_zero]
  calc
    ‖moment 0 z‖ ≤ ∫ x : ℝ, majorant 0 ‖z‖ x :=
      norm_integral_le_of_norm_le (majorant_int _ _) (Eventually.of_forall (kernel_bound 0 le_rfl))
    _ = Real.exp (1 + ‖z‖^2) * A := by
      simp [majorant, A, integral_const_mul]
    _ ≤ Real.exp (1 + ‖z‖^2) * Real.exp |A| := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [le_abs_self A, Real.add_one_le_exp |A|]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg (abs_nonneg A) (sq_nonneg ‖z‖)]

end IsingGraphCovers.PaperV
