module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Tactic

/-! Paper VI, §5: characteristic exponent for the signed cycle counts.
The coefficient of a cycle may contain several observation coordinates;
the same pair of counts is used for all of them. -/
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal
namespace IsingGraphCovers.PaperVI

variable {C Ω : Type} [Fintype C] [MeasurableSpace Ω] {μ : Measure Ω}

def cycleIncrement (X : C × Bool → Ω → ℝ) (u : C → ℝ) (ω : Ω) :=
  ∑ c, u c * (X (c,true) ω - X (c,false) ω)

def exponent (r : C → ℝ≥0) (u : C → ℝ) (t : ℝ) :=
  ∑ c, 2 * (r c : ℝ) * (1 - Real.cos (u c * t))

theorem poisson_exponent {X : C × Bool → Ω → ℝ} (r : C → ℝ≥0) (u : C → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = (poissonMeasure (r i.1)).map (Nat.cast : ℕ → ℝ)) (t : ℝ) :
    charFun (μ.map (cycleIncrement X u)) t = Complex.exp (-(exponent r u t : ℂ)) := by
  let s (i : C × Bool) := if i.2 then u i.1 else -u i.1
  let Y (i : C × Bool) (ω : Ω) := s i * X i ω
  have hy : iIndepFun Y μ := hi.comp (fun i x => s i * x) (by intro i; fun_prop)
  have hm' (i) : AEMeasurable (Y i) μ := ((hm i).const_mul _).aemeasurable
  have hsum : cycleIncrement X u = fun ω => ∑ i, Y i ω := by
    funext ω
    rw [cycleIncrement,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro c _
    simp [Y,s,mul_add,sub_eq_add_neg]
  have hcf (i) : charFun (μ.map (Y i)) t =
      Complex.exp ((r i.1 : ℂ) * (Complex.exp (↑(s i*t) * Complex.I) - 1)) := by
    unfold Y
    rw [charFun_map_mul_comp (hm i).aemeasurable,hl,charFun_map_cast_poissonMeasure]
  rw [hsum,hy.charFun_map_fun_sum_eq_prod hm',Finset.prod_apply]
  simp_rw [hcf]
  rw [← Complex.exp_sum,Fintype.sum_prod_type,exponent,Complex.ofReal_sum,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_bool]
  simp only [s,ite_true,Bool.false_eq_true,ite_false,neg_mul,Complex.ofReal_neg,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_cos]
  have e := Complex.two_cos ((u c : ℂ) * t)
  rw [neg_mul] at e
  linear_combination -(r c : ℂ) * e

/-- The shared survivor count cancels pathwise, even if its distribution
is not specified. The two independent innovations have the same mean. -/
theorem stationary_exponent {X : C × Bool → Ω → ℝ} (surv : C → Ω → ℝ)
    (γ R : C → ℝ) (h : ℝ) (r : C → ℝ≥0)
    (hr : ∀ c, (r c : ℝ) = γ c * (1 - Real.exp (-h * R c))) (w : C → ℝ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = (poissonMeasure (r i.1)).map (Nat.cast : ℕ → ℝ)) (t : ℝ) :
    charFun (μ.map (fun ω =>
      (∑ c, w c * (surv c ω + X (c,true) ω - γ c)) -
      (∑ c, w c * (surv c ω + X (c,false) ω - γ c)))) t =
      Complex.exp (-↑(∑ c, 2 * (γ c * (1 - Real.exp (-h * R c))) *
        (1 - Real.cos (w c * t)))) := by
  have e := poisson_exponent r w hm hi hl t
  simp only [exponent,hr] at e
  rw [← e]
  congr 2
  funext ω
  rw [← sum_sub_distrib,cycleIncrement]
  apply sum_congr rfl
  intro c _
  ring

/-- The independent-Poisson identity survives any distributionally
convergent truncation with a convergent real exponent. -/
theorem limit_exponent {μn : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : Tendsto μn atTop (𝓝 ν)) {E : ℕ → ℝ} {e t : ℝ}
    (he : Tendsto E atTop (𝓝 e))
    (hc : ∀ n, charFun (μn n : Measure ℝ) t = Complex.exp (-(E n : ℂ))) :
    charFun (ν : Measure ℝ) t = Complex.exp (-(e : ℂ)) := by
  have h' := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h t
  simp_rw [hc] at h'
  exact tendsto_nhds_unique h' (Complex.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp he).neg)

/-- Lévy's theorem in the parametrization of Proposition 5.2.
`law` specifies the candidate limit by its characteristic function. -/
theorem law_of_exponent_limit {μn : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {E : ℕ → ℝ → ℝ} {σ : ℝ}
    (hc : ∀ n t, charFun (μn n : Measure ℝ) t = Complex.exp (-(E n t : ℂ)))
    (he : ∀ t, Tendsto (fun n => E n t) atTop (𝓝 (σ * |t|)))
    (law : ∀ t, charFun (ν : Measure ℝ) t = Complex.exp (-(↑(σ * |t|) : ℂ))) :
    Tendsto μn atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp_rw [hc,law]
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (he t)).neg

end IsingGraphCovers.PaperVI
