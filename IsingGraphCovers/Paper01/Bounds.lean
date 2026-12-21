module

public import IsingGraphCovers.Common.Ensemble
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Part I, §§2–3. Exact finite tilt and the uniform slack in the
balanced shortest-cycle count. The latter is independent of the graph. -/
@[expose] public noncomputable section
namespace IsingGraphCovers

/-- After averaging the two ways of hiding inputs, one positive slack
works simultaneously on the cycle count b and the cut size k. -/
theorem balanced_margin {c μ b k : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ)
    (hb : 0 ≤ b) :
    0 < μ / (2 * max 1 (c + μ)) ∧
    c*b + μ / (2 * max 1 (c + μ)) * (b+k) ≤
      c*b + max (μ*b) (max (k-c*b) 0) := by
  let z := max (μ*b) (max (k-c*b) 0)
  have hz : μ*b ≤ z := le_max_left _ _
  have h0 : 0 ≤ z := le_trans (mul_nonneg hμ.le hb) hz
  have hz' : k-c*b ≤ z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp : 0 < 2 * max 1 (c + μ) := by positivity
  refine ⟨div_pos hμ hp, add_le_add_right ?_ _⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  calc
    μ * (b + k) ≤ z * (1 + (c + μ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hz hc, mul_le_mul_of_nonneg_left hz' hμ.le]
    _ ≤ z * (2 * max 1 (c + μ)) := by
      apply mul_le_mul_of_nonneg_left _ h0
      linarith [le_max_left (1 : ℝ) (c+μ), le_max_right (1 : ℝ) (c+μ)]

namespace Ensemble
open Real
variable {M : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ensemble M Ω)

/-- The derivative of the centered log moment is the tilted mean excess. -/
theorem centered_derivative (pB q : ℝ) :
    HasDerivAt (A.centered pB) (∑ H, A.prob q H * (log (A.Z H) - M*pB)) q := by
  have ht : HasDerivAt A.total (∑ H, A.weight q H * log (A.Z H)) q := by
    unfold total weight
    exact HasDerivAt.fun_sum fun H _ =>
      (show HasDerivAt (fun x : ℝ => x * log (A.Z H)) (log (A.Z H)) q by
        simpa using (hasDerivAt_id' q).mul_const (log (A.Z H))).exp
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have hm := (ht.div_const (Fintype.card Ω : ℝ)).log (div_pos (A.total_pos q) hn).ne'
  have ha := hm.sub (((hasDerivAt_id' q).mul_const (M : ℝ)).mul_const pB)
  convert ha using 1 <;> try rfl
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, A.sum_prob, one_mul]
  simp_rw [prob, div_mul_eq_mul_div, ← Finset.sum_div, div_div_div_cancel_right₀ hn.ne']

end Ensemble
end IsingGraphCovers
