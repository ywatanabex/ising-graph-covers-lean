module

public import IsingGraphCovers.Paper06.Cauchy
public import IsingGraphCovers.Paper06.Increments
public import IsingGraphCovers.Paper06.Fisher
public import IsingGraphCovers.Paper06.Lattice

/-! Interfaces to the renewal limit and the lattice subsequence law in §5. -/
public noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Topology Set
namespace IsingGraphCovers.PaperVI

/-- The input is convergence of the *real exponents* to the renewal integral.
The output is weak convergence; the target is specified by its characteristic
function as in Proposition 5.2. -/
theorem cauchy_of_renewal {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {E : ℕ → ℝ → ℝ} {g r α : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hα : 0 < α)
    (hc : ∀ n t, charFun (μ n : Measure ℝ) t = Complex.exp (-(E n t : ℂ)))
    (he : ∀ t, Tendsto (fun n => E n t) atTop
      (𝓝 (r/α * ∫ y : ℝ, exp y * (1 - cos ((t*g/α)*exp (-y))))))
    (law : ∀ t, charFun (ν : Measure ℝ) t =
      Complex.exp (-((π*r*g/(2*α^2)*|t| : ℝ) : ℂ))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply law_of_exponent_limit (σ := π*r*g/(2*α^2)) hc _ law
  intro t
  rw [← cycle_cauchy_scale t hg hr hα]
  exact he t

/-- Fubini for the limiting Fisher exponent. Its integral in the log-cost
coordinate is an L¹ norm; no boundedness of the Gaussian likelihoods is needed. -/
theorem mixed_exponent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hx : Integrable X μ) :
    (∫ y : ℝ, ∫ ω, exp y * (1 - cos (X ω * exp (-y))) ∂μ) =
      π/2 * ∫ ω, |X ω| ∂μ := by
  let F (y : ℝ) (ω : Ω) := exp y * (1 - cos (X ω * exp (-y)))
  have h (ω : Ω) : (∫ y, F y ω) = π/2 * |X ω| :=
    (integral_exp_one_sub_cos_eq _).trans (integral_one_sub_cos_div_sq _)
  have hm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
    have hm' : AEMeasurable (fun z : ℝ × Ω => X z.2) (volume.prod μ) :=
      hx.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    unfold Function.uncurry F
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have hint : Integrable (Function.uncurry F) (volume.prod μ) := by
    apply (integrable_prod_iff' hm).mpr
    refine ⟨Eventually.of_forall (fun ω => integrable_exp_one_sub_cos (X ω)),?_⟩
    have nn (ω : Ω) (y : ℝ) : ‖F y ω‖ = F y ω :=
      Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _)))
    simp only [Function.uncurry_apply_pair,nn,h]
    exact hx.abs.const_mul _
  rw [integral_integral_swap hint]
  simp only [← integral_const_mul,h]

theorem fisher_joint_exponent {Ω ι J : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype J]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ι → ℝ} {I : Matrix ι ι ℝ}
    {α g r : ℝ} (hg : 0 ≤ g) (hα : 0 < α) (h : FisherGaussian μ Z I α)
    (θ : J → ℝ) (v : J → ι → ℝ) :
    let X := fun ω => ∑ j, θ j * exp (fisherLog I α Z (v j) ω)
    r/α * (∫ y : ℝ, ∫ ω, exp y * (1 - cos ((g/α * X ω) * exp (-y))) ∂μ) =
      π*r*g/(2*α^2) * ∫ ω, |X ω| ∂μ := by
  intro X
  have hx : Integrable X μ := integrable_finsetSum _ (fun j _ => (h.integrable (v j)).const_mul _)
  rw [mixed_exponent (hx.const_mul (g/α))]
  simp_rw [abs_mul,abs_of_nonneg (div_nonneg hg hα.le),integral_const_mul]
  ring

/-- A full-sequence sign law even though the displacement laws need not
converge along the full sequence. The endpoint residue b is allowed. -/
theorem lattice_full_signs {q b c : ℝ} (hq : 1 < q) (hb : 0 < b) (hc : 0 < c)
    (phase : ℕ → ℝ) (hp : ∀ n, phase n ∈ Icc 0 b)
    (μ : ℕ → ProbabilityMeasure ℝ) (law : ℝ → ProbabilityMeasure ℝ)
    (hlim : ∀ η ∈ Icc 0 b, ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      Tendsto (phase ∘ n) atTop (𝓝 η) → Tendsto (μ ∘ n) atTop (𝓝 (law η)))
    (hs : ∀ η ∈ Icc 0 b, (law η : Measure ℝ).map Neg.neg = law η)
    (hd : ∀ η ∈ Icc 0 b, ∀ i : ℕ, poissonSplit (law η) (latticeJump q b η i)
      (latticeRate q b c η i).toNNReal) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Ioi 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (μ n : Measure ℝ).real (Iio 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun n => (μ n : Measure ℝ).real {0}) atTop (𝓝 0) := by
  have sub (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
      ∃ m : ℕ → ℕ,
        Tendsto (fun i => (μ (n (m i)) : Measure ℝ).real (Ioi 0)) atTop (𝓝 (1/2)) ∧
        Tendsto (fun i => (μ (n (m i)) : Measure ℝ).real (Iio 0)) atTop (𝓝 (1/2)) ∧
        Tendsto (fun i => (μ (n (m i)) : Measure ℝ).real {0}) atTop (𝓝 0) := by
    obtain ⟨η,hη,m,hm,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => hp (n i))
    have := lattice_nullSingleton hq hb hc (hd η hη)
    exact ⟨m,lattice_sign_limits (hlim η hη (n ∘ m) (hn.comp hm.tendsto_atTop) ht)
      (hs η hη) (measure_singleton 0)⟩
  refine ⟨tendsto_of_subseq_tendsto fun n hn => ?_,tendsto_of_subseq_tendsto fun n hn => ?_,
    tendsto_of_subseq_tendsto fun n hn => ?_⟩
  · exact ⟨_,(sub n hn).choose_spec.1⟩
  · exact ⟨_,(sub n hn).choose_spec.2.1⟩
  · exact ⟨_,(sub n hn).choose_spec.2.2⟩

end IsingGraphCovers.PaperVI
