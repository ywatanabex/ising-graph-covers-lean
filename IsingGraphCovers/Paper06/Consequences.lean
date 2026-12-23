module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic

/-! Paper VI, consequences of the static and stationary approximations. -/
@[expose] public noncomputable section
open Filter Topology Finset
open scoped RealInnerProductSpace
namespace IsingGraphCovers.PaperVI

/-- The mean term is `μ b^ℓ`, not `μ log (1+b^ℓ)`. -/
def cycleTerm (ℓ : ℕ) (Z μ b : ℂ) := Z * Complex.log (1 + b^ℓ) - μ * b^ℓ

def edgeTerm (ℓ : ℕ) (Z μ q : ℂ) :=
  (ℓ:ℂ) * q / (q^ℓ+1) * (Z - (1+q⁻¹^ℓ)*μ)

theorem cycle_derivative (ℓ : ℕ) (hℓ : 0 < ℓ) (Z μ : ℂ) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (cycleTerm ℓ Z μ) (edgeTerm ℓ Z μ q) (q:ℂ)⁻¹ := by
  have hs : 1 + (q:ℂ)⁻¹^ℓ ∈ Complex.slitPlane := by
    exact_mod_cast (Complex.ofReal_mem_slitPlane.mpr
      (show 0 < 1+(q⁻¹)^ℓ by positivity))
  have h := (hasDerivAt_id' (q:ℂ)⁻¹).pow ℓ
  have he := (((h.const_add 1).clog hs).const_mul Z).sub (h.const_mul μ)
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hden : (q:ℂ)^ℓ+1 ≠ 0 := by exact_mod_cast (show 0 < q^ℓ+1 by positivity).ne'
  have e : (q:ℂ)⁻¹^(ℓ-1) = (q:ℂ)/(q:ℂ)^ℓ := by
    rw [inv_pow, pow_sub₀ _ hq' hℓ, pow_one, ← div_eq_mul_inv, inv_div]
  unfold cycleTerm edgeTerm
  convert he using 1
  simp only [Pi.pow_apply]
  rw [e, inv_pow, show (1:ℂ) + ((q:ℂ)^ℓ)⁻¹ = ((q:ℂ)^ℓ+1)/(q:ℂ)^ℓ by field_simp]
  field_simp

/-- Differentiate the locally uniform limit of the cycle series at 1/q. -/
theorem edge_series {Z μ : ℕ → ℂ} {q : ℝ} (hq : 0 < q) {U : Set ℂ}
    (ho : IsOpen U) (hu : (q:ℂ)⁻¹ ∈ U) {L : ℂ → ℂ}
    (hc : TendstoLocallyUniformlyOn
      (fun n b => ∑ ℓ ∈ Icc 3 n, cycleTerm ℓ (Z ℓ) (μ ℓ) b) L atTop U)
    (hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ
      (fun b => ∑ ℓ ∈ Icc 3 n, cycleTerm ℓ (Z ℓ) (μ ℓ) b) U) :
    Tendsto (fun n : ℕ => ∑ ℓ ∈ Icc 3 n, edgeTerm ℓ (Z ℓ) (μ ℓ) q)
      atTop (𝓝 (deriv L (q:ℂ)⁻¹)) := by
  apply ((hc.deriv hd ho).tendsto_at hu).congr
  intro n
  exact (HasDerivAt.fun_sum (u := Icc 3 n) (fun ℓ hℓ =>
    cycle_derivative ℓ (by have := (mem_Icc.mp hℓ).1; omega) (Z ℓ) (μ ℓ) hq)).deriv

theorem common_edge {ι K : Type} [TopologicalSpace K] {l : Filter ι}
    {x y : ι → K} {z : K} (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z))
    {f : ι → K → ℝ} {g : K → ℝ} (h : TendstoUniformly f g l)
    (hg : ContinuousAt g z) :
    Tendsto (fun i => f i (x i)) l (𝓝 (g z)) ∧
      Tendsto (fun i => f i (x i) - f i (y i)) l (𝓝 0) := by
  have a := h.tendsto_comp hg hx
  have b := h.tendsto_comp hg hy
  exact ⟨a,by simpa using a.sub b⟩

/-- The first-order shift in the scaled critical zero when the
amplitude and the implicit zero derivatives have the stated values. -/
theorem critical_shift {q d A D ℒ Ψγ Ψu u' : ℝ} (hd : d = q+1) (hq : 1 < q)
    (hA : A = d*(q^2-1)/(2*q)) (hD : D = d^2*(d-2)/(12*q))
    (hu : u' = -Ψγ / Ψu) :
    -(-12*D/(d*q*A)*ℒ*Ψγ)/Ψu = -2/(d*q)*ℒ*u' := by
  have hq' : 0 < q := by linarith
  have hp : 0 < q^2-1 := by nlinarith
  have hc : 12*D/(d*q*A) = 2/(d*q) := by
    rw [hA,hD,hd]
    field_simp
    ring
  rw [neg_mul,neg_div (d*q*A),hc,hu]
  ring

section Covariance
/- In the centered L² space `⟪X,Y⟫` is the covariance. The off-diagonal
terms vanish by independence across distinct cycle types. -/
variable {C H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem diagonal (s : Finset C) (X Y : C → H) (w : C → ℝ)
    (off : ∀ i j, i ≠ j → ⟪X i,Y j⟫ = 0) :
    ⟪∑ i ∈ s, w i • X i, ∑ i ∈ s, w i • Y i⟫ =
      ∑ i ∈ s, w i ^ 2 * ⟪X i,Y i⟫ := by
  classical
  rw [sum_inner]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum,sum_eq_single_of_mem i hi,real_inner_smul_left,real_inner_smul_right]
  · ring
  · intro j _ hji
    rw [real_inner_smul_left,real_inner_smul_right,off i j hji.symm]
    ring

theorem weighted_summable [CompleteSpace H] (X : C → H) (w γ : C → ℝ)
    (hvar : ∀ i, ⟪X i,X i⟫ = γ i)
    (off : ∀ i j, i ≠ j → ⟪X i,X j⟫ = 0)
    (hs : Summable (fun i => w i ^ 2 * γ i)) : Summable (fun i => w i • X i) := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  obtain ⟨s,ht⟩ := summable_iff_vanishing_norm.mp hs (ε^2) (by positivity)
  refine ⟨s, fun t h => ?_⟩
  have he := diagonal t X X w off
  simp_rw [real_inner_self_eq_norm_sq] at he
  have hv (i) := (real_inner_self_eq_norm_sq (X i)).symm.trans (hvar i)
  simp_rw [hv] at he
  have hn := (le_abs_self _).trans_lt (ht t h)
  nlinarith

/-- `S` denotes shared survivors; `A` and `B` are the innovations before
and after the lag. Only the shared term contributes. -/
theorem survivor_covariance (S A B : H) (γ R τ : ℝ)
    (hs : ⟪S,S⟫ = γ * Real.exp (-R * |τ|))
    (h₁ : ⟪A,S⟫ = 0) (h₂ : ⟪S,B⟫ = 0) (h₃ : ⟪A,B⟫ = 0) :
    ⟪S+A,S+B⟫ = γ * Real.exp (-R * |τ|) := by
  simp only [inner_add_left,inner_add_right,hs,h₁,h₂,h₃,add_zero]

theorem stationary_covariance [CompleteSpace H] (X Y : C → H) (w γ R : C → ℝ) (τ : ℝ)
    (hx : ∀ i, ⟪X i,X i⟫ = γ i) (hy : ∀ i, ⟪Y i,Y i⟫ = γ i)
    (xx : ∀ i j, i ≠ j → ⟪X i,X j⟫ = 0)
    (yy : ∀ i j, i ≠ j → ⟪Y i,Y j⟫ = 0)
    (xy : ∀ i j, i ≠ j → ⟪X i,Y j⟫ = 0)
    (lag : ∀ i, ⟪X i,Y i⟫ = γ i * Real.exp (-R i * |τ|))
    (hs : Summable (fun i => w i ^ 2 * γ i)) :
    HasSum (fun i => w i ^ 2 * γ i * Real.exp (-R i * |τ|))
      ⟪∑' i, w i • X i, ∑' i, w i • Y i⟫ := by
  have a := (weighted_summable X w γ hx xx hs).hasSum
  have b := (weighted_summable Y w γ hy yy hs).hasSum
  apply (Filter.Tendsto.inner (𝕜 := ℝ) a b).congr
  intro s
  rw [diagonal s X Y w xy]
  simp only [lag,mul_assoc]

end Covariance
end IsingGraphCovers.PaperVI
