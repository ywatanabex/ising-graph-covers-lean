module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Proposition 5.3: Gaussian calculation after the joint limit.
The input laws are for the original projections, not for the tilted ones. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped NNReal

namespace IsingGraphCovers.PaperVI

noncomputable section

variable {ι E Ω : Type*} [Fintype ι] [Fintype E] [MeasurableSpace Ω]

/-- Index `E` by allowed transitions, with weights `p a * P a b`. -/
def fisherInformation (weight : E → ℝ) (ψ : E → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ e, weight e • vecMulVec (ψ e) (ψ e)

omit [Fintype ι] in
theorem fisherInformation_posSemidef {weight : E → ℝ} (hw : ∀ e, 0 ≤ weight e)
    (ψ : E → ι → ℝ) : (fisherInformation weight ψ).PosSemidef := by
  apply posSemidef_sum
  intro e _
  simpa using (posSemidef_vecMulVec_self_star (ψ e)).smul (hw e)

def fisherVariance (I : Matrix ι ι ℝ) (α : ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (I *ᵥ v) / α

theorem fisherVariance_nonneg {I : Matrix ι ι ℝ} (hI : I.PosSemidef)
    {α : ℝ} (hα : 0 < α) (v : ι → ℝ) : 0 ≤ fisherVariance I α v := by
  apply div_nonneg _ hα.le
  simpa using hI.dotProduct_mulVec_nonneg v

def fisherLog (I : Matrix ι ι ℝ) (α : ℝ) (Z : Ω → ι → ℝ) (v : ι → ℝ) (ω : Ω) :=
  v ⬝ᵥ Z ω - fisherVariance I α v / 2

/-- Scalar projection formulation of the centered normal law with covariance `I / α`.
Zero variance is allowed. -/
def FisherGaussian (μ : Measure Ω) (Z : Ω → ι → ℝ) (I : Matrix ι ι ℝ) (α : ℝ) : Prop :=
  ∀ v, ∃ s : ℝ≥0, (s : ℝ) = fisherVariance I α v ∧
    HasLaw (fun ω ↦ v ⬝ᵥ Z ω) (gaussianReal 0 s) μ

variable {μ : Measure Ω} {Z : Ω → ι → ℝ} {I : Matrix ι ι ℝ} {α : ℝ}

theorem FisherGaussian.normalized (h : FisherGaussian μ Z I α) (v : ι → ℝ) :
    ∫ ω, exp (fisherLog I α Z v ω) ∂μ = 1 := by
  obtain ⟨s, hs, hl⟩ := h v
  have hm := mgf_gaussianReal hl 1
  simp only [mgf, one_mul, zero_add, one_pow, mul_one, hs] at hm
  simp only [fisherLog, exp_sub, integral_div, hm, div_self (exp_pos _).ne']

theorem FisherGaussian.integrable (h : FisherGaussian μ Z I α) (v : ι → ℝ) :
    Integrable (fun ω ↦ exp (fisherLog I α Z v ω)) μ := by
  by_contra hn
  exact one_ne_zero ((h.normalized v).symm.trans (integral_undef hn))

omit [MeasurableSpace Ω] in
private theorem fisher_interpolate (v w : ι → ℝ) (t : ℝ) (ω : Ω) :
    fisherLog I α Z v ω + t * (fisherLog I α Z w ω - fisherLog I α Z v ω) =
      fisherLog I α Z ((1 - t) • v + t • w) ω +
        (-fisherVariance I α (v - w) / 2 * t + fisherVariance I α (v - w) * t ^ 2 / 2) := by
  simp only [fisherLog, fisherVariance, mulVec_add, mulVec_sub, mulVec_smul,
    add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Under the `v` tilt, `log (L_w / L_v)` is normal. Derived by identifying
the full MGF; no nonsingularity or tilted projection hypothesis is needed. -/
theorem FisherGaussian.tilted_ratio (h : FisherGaussian μ Z I α)
    (v w : ι → ℝ) {d : ℝ} (hd : d ^ 2 = fisherVariance I α (v - w)) :
    (μ.tilted (fisherLog I α Z v)).map
      (fun ω ↦ fisherLog I α Z w ω - fisherLog I α Z v ω) =
      gaussianReal (-(d ^ 2) / 2) ⟨d ^ 2, sq_nonneg d⟩ := by
  let R := fun ω ↦ fisherLog I α Z w ω - fisherLog I α Z v ω
  let ν := μ.tilted (fisherLog I α Z v)
  let s : ℝ≥0 := ⟨d ^ 2, sq_nonneg d⟩
  let G := gaussianReal (-(d ^ 2) / 2) s
  have : IsProbabilityMeasure G := instIsProbabilityMeasureGaussianReal _ s
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hm : mgf id G = mgf R ν := by
    funext t
    unfold G
    rw [mgf_id_gaussianReal]
    change _ = ∫ ω, exp (t * R ω) ∂μ.tilted (fisherLog I α Z v)
    rw [integral_tilted, h.normalized]
    simp only [R, div_one, smul_eq_mul, ← exp_add, fisher_interpolate]
    change exp (-(d ^ 2) / 2 * t + d ^ 2 * t ^ 2 / 2) = _
    rw [hd]
    simp_rw [exp_add (fisherLog _ _ _ _ _)]
    rw [integral_mul_const, h.normalized, one_mul]
  have hc : complexMGF id G = complexMGF R ν := by
    funext z
    exact eqOn_complexMGF_of_mgf hm (show z.re ∈ interior (integrableExpSet id G) by
      unfold G
      rw [integrableExpSet_id_gaussianReal, interior_univ]
      exact Set.mem_univ _)
  have ha (u : ι → ℝ) : AEMeasurable (fisherLog I α Z u) ν := by
    obtain ⟨_, _, hu⟩ := h u
    exact (hu.aemeasurable.sub_const _).mono_ac (tilted_absolutelyContinuous _ _)
  have hr : AEMeasurable R ν := (ha w).sub (ha v)
  change ν.map R = G
  simpa only [Measure.map_id] using (Measure.ext_of_complexMGF_eq aemeasurable_id hr hc).symm

/-- Standard normal distribution function. -/
def fisherPhi (a : ℝ) := (gaussianReal 0 1).real (Set.Iic a)

/- Negative sign, taking value zero at a tie so even a degenerate projection works. -/
private def side (x : ℝ) : ℝ := if x < 0 then 1 else if 0 < x then -1 else 0

private theorem measurable_side : Measurable side := by
  unfold side
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

private theorem side_neg (x : ℝ) : side (-x) = -side x := by
  rcases lt_trichotomy x 0 with h | h | h <;> simp [side, *] <;> grind

private theorem side_integral (a : ℝ) :
    ∫ x, side (x - a) ∂gaussianReal 0 1 = 2 * fisherPhi a - 1 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hi : Integrable ((Set.Iic a).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  calc
    _ = ∫ x, 2 * (Set.Iic a).indicator (1 : ℝ → ℝ) x - 1 ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      have hn : ∀ᵐ x ∂gaussianReal 0 1, x ≠ a := by
        rw [ae_iff]
        simp
      filter_upwards [hn] with x hx
      rcases hx.lt_or_gt with h | h
      · norm_num [side, sub_neg.mpr h, Set.indicator, h.le]
      · norm_num [side, sub_pos.mpr h, not_lt.mpr (sub_pos.mpr h).le, Set.indicator, h.not_ge]
    _ = _ := by
      rw [integral_sub (hi.const_mul 2) (integrable_const _), integral_const_mul,
        integral_indicator_one measurableSet_Iic]
      simp [fisherPhi]

theorem fisherPhi_zero : fisherPhi 0 = 1 / 2 := by
  have he := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ ↦ -x)
    (by fun_prop) measurable_side.aestronglyMeasurable
  rw [gaussianReal_map_neg, neg_zero] at he
  simp_rw [side_neg, integral_neg] at he
  have hi := side_integral 0
  simp only [sub_zero] at hi
  linarith

private theorem side_normal {d : ℝ} (hd : 0 ≤ d) :
    ∫ x, side x ∂gaussianReal (-(d ^ 2) / 2) ⟨d ^ 2, sq_nonneg d⟩ =
      2 * fisherPhi (d / 2) - 1 := by
  have hm : (gaussianReal 0 1).map (fun x ↦ d * x + -(d ^ 2) / 2) =
      gaussianReal (-(d ^ 2) / 2) ⟨d ^ 2, sq_nonneg d⟩ := by
    rw [← Function.comp_def (fun x : ℝ ↦ x + -(d ^ 2) / 2) (fun x ↦ d * x),
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    rfl
  rw [← hm, integral_map (by fun_prop) measurable_side.aestronglyMeasurable]
  rcases hd.eq_or_lt with h | h
  · subst d
    norm_num [fisherPhi_zero, side]
  rw [← side_integral]
  apply integral_congr_ae
  filter_upwards with x
  rw [show d * x + -(d ^ 2) / 2 = d * (x - d / 2) by ring]
  have hn (y : ℝ) : d * y < 0 ↔ y < 0 := by
    simpa using (show d * y < d * 0 ↔ y < 0 from mul_lt_mul_iff_right₀ h)
  simp only [side, hn, mul_pos_iff_of_pos_left h]

private def sideWeight (I : Matrix ι ι ℝ) (α : ℝ) (Z : Ω → ι → ℝ)
    (v w : ι → ℝ) (ω : Ω) :=
  exp (fisherLog I α Z v ω) * side (fisherLog I α Z w ω - fisherLog I α Z v ω)

private theorem FisherGaussian.log_measurable (h : FisherGaussian μ Z I α) (v : ι → ℝ) :
    AEMeasurable (fisherLog I α Z v) μ := by
  obtain ⟨_, _, hv⟩ := h v
  exact hv.aemeasurable.sub_const _

private theorem FisherGaussian.integrable_side (h : FisherGaussian μ Z I α) (v w : ι → ℝ) :
    Integrable (sideWeight I α Z v w) μ := by
  have hm := (h.log_measurable w).sub (h.log_measurable v)
  apply (h.integrable v).mul_bdd (c := 1)
    (measurable_side.comp_aemeasurable hm).aestronglyMeasurable
  filter_upwards with ω
  simp only [Function.comp_apply, side]
  split_ifs <;> simp

private theorem FisherGaussian.side_mean (h : FisherGaussian μ Z I α)
    (v w : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (he : d ^ 2 = fisherVariance I α (v - w)) :
    ∫ ω, sideWeight I α Z v w ω ∂μ = 2 * fisherPhi (d / 2) - 1 := by
  have hm : AEMeasurable (fun ω ↦ fisherLog I α Z w ω - fisherLog I α Z v ω)
      (μ.tilted (fisherLog I α Z v)) :=
    ((h.log_measurable w).sub (h.log_measurable v)).mono_ac (tilted_absolutelyContinuous _ _)
  rw [← side_normal hd, ← h.tilted_ratio v w he,
    integral_map hm measurable_side.aestronglyMeasurable, integral_tilted, h.normalized]
  simp [sideWeight]

private theorem abs_exp_sub_exp (a b : ℝ) :
    |exp a - exp b| = exp a * side (b - a) + exp b * side (a - b) := by
  rw [← neg_sub b a, side_neg]
  rcases lt_trichotomy a b with h | h | h
  · rw [abs_of_neg (sub_neg.mpr (exp_lt_exp.mpr h))]
    simp [side, sub_pos.mpr h, not_lt.mpr (sub_pos.mpr h).le]
    ring
  · simp [h, side]
  · rw [abs_of_pos (sub_pos.mpr (exp_lt_exp.mpr h))]
    simp [side, sub_neg.mpr h]
    ring

/-- The L¹ distance, including directions in the kernel of the Fisher matrix. -/
theorem FisherGaussian.distance (h : FisherGaussian μ Z I α)
    (v w : ι → ℝ) {d : ℝ} (hd : 0 ≤ d) (he : d ^ 2 = fisherVariance I α (v - w)) :
    ∫ ω, |exp (fisherLog I α Z v ω) - exp (fisherLog I α Z w ω)| ∂μ =
      4 * fisherPhi (d / 2) - 2 := by
  have he' : d ^ 2 = fisherVariance I α (w - v) := by
    rw [he, ← neg_sub v w]
    simp only [fisherVariance, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  simp_rw [abs_exp_sub_exp]
  change (∫ ω, sideWeight I α Z v w ω + sideWeight I α Z w v ω ∂μ) = _
  rw [integral_add (h.integrable_side v w) (h.integrable_side w v),
    h.side_mean v w hd he, h.side_mean w v hd he']
  ring

/-- Difference scale in the limiting exponent. -/
theorem FisherGaussian.difference_scale (h : FisherGaussian μ Z I α)
    (v w : ι → ℝ) (σ₀ : ℝ) (hI : I.PosSemidef) (hα : 0 < α) :
    σ₀ * (∫ ω, |exp (fisherLog I α Z v ω) - exp (fisherLog I α Z w ω)| ∂μ) =
      σ₀ * (4 * fisherPhi (√(fisherVariance I α (v - w)) / 2) - 2) := by
  rw [h.distance v w (sqrt_nonneg _) (sq_sqrt (fisherVariance_nonneg hI hα _))]

/-- Coordinate restriction of the limiting characteristic function. -/
theorem FisherGaussian.coordinate_cf (h : FisherGaussian μ Z I α) (v : ι → ℝ) (σ₀ t : ℝ) :
    exp (-σ₀ * ∫ ω, |t * exp (fisherLog I α Z v ω)| ∂μ) = exp (-σ₀ * |t|) := by
  simp_rw [abs_mul, abs_of_pos (exp_pos _), integral_const_mul, h.normalized, mul_one]

/-- Restriction to the contrast `(t,-t)`. At zero distance the result is identically one. -/
theorem FisherGaussian.difference_cf (h : FisherGaussian μ Z I α) (v w : ι → ℝ)
    (σ₀ t : ℝ) {d : ℝ} (hd : 0 ≤ d) (he : d ^ 2 = fisherVariance I α (v - w)) :
    exp (-σ₀ * ∫ ω, |t * exp (fisherLog I α Z v ω) + -t * exp (fisherLog I α Z w ω)| ∂μ) =
      exp (-(σ₀ * (4 * fisherPhi (d / 2) - 2)) * |t|) := by
  simp_rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, abs_mul, integral_const_mul,
    h.distance v w hd he]
  congr 1
  ring

end

end IsingGraphCovers.PaperVI
