module

public import IsingGraphCovers.Paper06.Increments
public import IsingGraphCovers.Paper06.Kernel

/-! The last step of the different-kernel argument in §5. A partition
of the cycle types separates the two exponents if the energy on the
wrong side vanishes. The estimates are independent of the number of types. -/
public noncomputable section
open Real Finset Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace IsingGraphCovers.PaperVI

private theorem cos_cross (a b : ℝ) :
    |(1-cos (a+b)) - (1-cos a) - (1-cos b)| ≤
      2 * √(1-cos a) * √(1-cos b) := by
  have h₁ := sub_nonneg.mpr (cos_le_one a)
  have h₂ := sub_nonneg.mpr (cos_le_one b)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,cos_add,mul_pow,mul_pow,sq_sqrt h₁,sq_sqrt h₂]
  have h (t : ℝ) : sin t ^ 2 + (1-cos t)^2 = 2*(1-cos t) := by
    nlinarith [sin_sq_add_cos_sq t]
  have he : (sin a * sin b - (1-cos a)*(1-cos b))^2 +
      (sin a * (1-cos b) + sin b * (1-cos a))^2 =
      (sin a ^ 2 + (1-cos a)^2)*(sin b ^ 2 + (1-cos b)^2) := by ring
  rw [h,h] at he
  rw [show 1-(cos a*cos b-sin a*sin b)-(1-cos a)-(1-cos b) =
    sin a*sin b-(1-cos a)*(1-cos b) by ring]
  linarith [sq_nonneg (sin a*(1-cos b)+sin b*(1-cos a))]

variable {C : Type}

@[expose] def energy (s : Finset C) (m x : C → ℝ) :=
  ∑ i ∈ s, m i * (1 - cos (x i))

theorem cross_bound (s : Finset C) (m x y : C → ℝ) (hm : ∀ i, 0 ≤ m i) :
    |energy s m (x+y) - energy s m x - energy s m y| ≤
      2 * √(energy s m x) * √(energy s m y) := by
  unfold energy
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hn (z : C → ℝ) (i : C) := mul_nonneg (hm i) (sub_nonneg.mpr (cos_le_one (z i)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_sqrt_mul_sqrt_le s (hn x) (hn y)) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_nonneg (hm i),Pi.add_apply,
    Real.sqrt_mul (hm i),Real.sqrt_mul (hm i)]
  apply (mul_le_mul_of_nonneg_left (cos_cross _ _) (hm i)).trans
  apply le_of_eq
  linear_combination -2 * √(1-cos (x i)) * √(1-cos (y i)) * Real.sq_sqrt (hm i)

theorem separated_exponents [DecidableEq C] {ι : Type} {l : Filter ι} (s t : ι → Finset C)
    (m x y : ι → C → ℝ) (hm : ∀ i c, 0 ≤ m i c)
    (hd : ∀ i, Disjoint (s i) (t i)) {a b : ℝ}
    (hx : Tendsto (fun i => energy (s i) (m i) (x i)) l (𝓝 a))
    (hy : Tendsto (fun i => energy (t i) (m i) (y i)) l (𝓝 b))
    (hx' : Tendsto (fun i => energy (t i) (m i) (x i)) l (𝓝 0))
    (hy' : Tendsto (fun i => energy (s i) (m i) (y i)) l (𝓝 0)) :
    Tendsto (fun i => energy (s i ∪ t i) (m i) (x i + y i)) l (𝓝 (a+b)) := by
  classical
  have aux (u : ι → Finset C) {c d : ℝ}
      (h₁ : Tendsto (fun i => energy (u i) (m i) (x i)) l (𝓝 c))
      (h₂ : Tendsto (fun i => energy (u i) (m i) (y i)) l (𝓝 d))
      (hz : c = 0 ∨ d = 0) :
      Tendsto (fun i => energy (u i) (m i) (x i + y i)) l (𝓝 (c+d)) := by
    have h := (h₁.sqrt.const_mul 2).mul h₂.sqrt
    rw [show 2*√c*√d = 0 by rcases hz with rfl | rfl <;> simp] at h
    have e : Tendsto (fun i => energy (u i) (m i) (x i + y i) -
        energy (u i) (m i) (x i) - energy (u i) (m i) (y i)) l (𝓝 0) :=
      squeeze_zero_norm (fun i => cross_bound (u i) (m i) (x i) (y i) (hm i)) h
    have r := (e.add h₂).add h₁
    simpa [add_comm] using r
  have r := (aux s hx hy' (Or.inr rfl)).add (aux t hx' hy (Or.inl rfl))
  simp only [add_zero,zero_add] at r
  exact r.congr fun i => (sum_union (hd i)).symm

/-- For the limiting random vector, additivity of all projected
exponents gives independence of the distinct-kernel blocks. -/
theorem independent_blocks {J Ω : Type} [Fintype J] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : J → Ω → ℝ}
    (hm : ∀ j, AEMeasurable (X j) μ) (e : J → ℝ → ℝ)
    (marginal : ∀ j t, charFun (μ.map (X j)) t = Complex.exp (-(e j t : ℂ)))
    (joint : ∀ t : EuclideanSpace ℝ J,
      charFun (μ.map (fun ω => toLp 2 (X · ω))) t =
        Complex.exp (-↑(∑ j, e j (t j)))) : iIndepFun X μ := by
  apply (iIndepFun_iff_charFun_pi hm).mpr
  intro t
  rw [joint,Complex.ofReal_sum,← sum_neg_distrib,Complex.exp_sum]
  simp_rw [marginal]

end IsingGraphCovers.PaperVI
