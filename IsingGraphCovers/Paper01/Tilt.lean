module

public import IsingGraphCovers.Common.Ensemble
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Paper I, Theorem D. A compact interval of real powers suffices to
maximize a window probability. The two comparison events need only be
separated in log partition function, with a lower bound on their mass. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble

open Real MeasureTheory
variable {M : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ensemble M Ω)

def eventMass (q : ℝ) (S : Finset Ω) := ∑ i ∈ S, A.prob q i

theorem eventMass_nonneg (q : ℝ) (S : Finset Ω) : 0 ≤ A.eventMass q S :=
  Finset.sum_nonneg fun i _ => (A.prob_pos q i).le

theorem eventMass_le_one (q : ℝ) (S : Finset Ω) : A.eventMass q S ≤ 1 := by
  calc
    _ ≤ ∑ i, A.prob q i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => (A.prob_pos q i).le)
    _ = 1 := A.sum_prob q

theorem continuous_eventMass (S : Finset Ω) : Continuous fun q => A.eventMass q S := by
  unfold eventMass
  apply continuous_finsetSum
  intro i _
  exact Continuous.div (by unfold weight; fun_prop)
    (by unfold total weight; fun_prop) (fun q => (A.total_pos q).ne')

/-- Cross-multiply the two event probabilities before discarding the
comparison event under the new tilt. No division by the target mass. -/
theorem eventMass_compare (S B : Finset Ω) (q t D : ℝ)
    (sep : ∀ i ∈ S, ∀ j ∈ B, D ≤ t * (log (A.Z j) - log (A.Z i))) :
    A.eventMass (q+t) S * A.eventMass q B ≤ exp (-D) * A.eventMass q S := by
  have pair (i : Ω) (hi : i ∈ S) (j : Ω) (hj : j ∈ B) :
      A.prob (q+t) i * A.prob q j ≤ exp (-D) * A.prob q i * A.prob (q+t) j := by
    unfold prob weight
    rw [div_mul_div_comm, ← mul_div_assoc (exp (-D)), div_mul_div_comm,
      mul_comm (A.total q), ← exp_add, ← exp_add, ← exp_add]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith [sep i hi j hj]))
      (mul_pos (A.total_pos _) (A.total_pos _)).le
  calc
    _ ≤ (exp (-D) * A.eventMass q S) * A.eventMass (q+t) B := by
      unfold eventMass
      conv_rhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum (pair i hi)
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (A.eventMass_nonneg q S))
      (A.eventMass_le_one _ B)

/-- A single power in the specified interval beats every probability
mixture of real powers, even if the comparison events depend on M. -/
theorem best_power (S L R : Finset Ω) (q C d : ℝ) (hC : 0 ≤ C) (hd : 0 < d)
    (left : ∀ i ∈ S, ∀ j ∈ L, d ≤ log (A.Z i) - log (A.Z j))
    (right : ∀ i ∈ S, ∀ j ∈ R, d ≤ log (A.Z j) - log (A.Z i))
    (hL : exp (-C) ≤ A.eventMass q L) (hR : exp (-C) ≤ A.eventMass q R) :
    ∃ p ∈ Set.Icc (q-C/d) (q+C/d),
      (∀ b : ℝ, A.eventMass b S ≤ A.eventMass p S) ∧
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
        (∫ b, A.eventMass b S ∂μ) ≤ A.eventMass p S := by
  have hq : q ∈ Set.Icc (q-C/d) (q+C/d) :=
    ⟨sub_le_self _ (div_nonneg hC hd.le), le_add_of_nonneg_right (div_nonneg hC hd.le)⟩
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨q, hq⟩
    (A.continuous_eventMass S).continuousOn
  have tail (b : ℝ) (B : Finset Ω) (hB : exp (-C) ≤ A.eventMass q B)
      (sep : ∀ i ∈ S, ∀ j ∈ B, C ≤ (b-q) * (log (A.Z j) - log (A.Z i))) :
      A.eventMass b S ≤ A.eventMass q S := by
    have h := A.eventMass_compare S B q (b-q) C sep
    rw [show q + (b-q) = b by ring, mul_comm (exp (-C))] at h
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hB (A.eventMass_nonneg b S)).trans h) (exp_pos _)
  have bound (b : ℝ) : A.eventMass b S ≤ A.eventMass p S := by
    rcases lt_or_ge b (q-C/d) with h|h
    · apply le_trans (tail b L hL ?_) (hmax hq)
      intro i hi j hj
      have ht : C/d < q-b := by linarith
      have ht' := (div_lt_iff₀ hd).mp ht
      have hn := (div_nonneg hC hd.le).trans ht.le
      nlinarith [mul_le_mul_of_nonneg_left (left i hi j hj) hn]
    rcases le_or_gt b (q+C/d) with h'|h'
    · exact hmax ⟨h,h'⟩
    · apply le_trans (tail b R hR ?_) (hmax hq)
      intro i hi j hj
      have ht : C/d < b-q := by linarith
      exact ((div_lt_iff₀ hd).mp ht).le.trans
        (mul_le_mul_of_nonneg_left (right i hi j hj) ((div_nonneg hC hd.le).trans ht.le))
  refine ⟨p, hp, bound, ?_⟩
  intro μ hμ
  have hInt : Integrable (fun b => A.eventMass b S) μ :=
    (integrable_const (A.eventMass p S)).mono (A.continuous_eventMass S).aestronglyMeasurable
      (Filter.Eventually.of_forall fun b => by
        simp only [Real.norm_eq_abs, abs_of_nonneg (A.eventMass_nonneg _ _)]
        exact bound b)
  simpa using integral_mono hInt (integrable_const (A.eventMass p S)) bound

end IsingGraphCovers.Ensemble
