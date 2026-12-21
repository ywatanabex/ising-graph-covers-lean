module

public import IsingGraphCovers.Paper01.Tilt
public import Mathlib.Tactic

/-! The finite half-probability center in Theorems A and C.
No asymptotic information about the location of the center is an input. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real
variable {M : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (A : Ensemble M Ω)
  {S : Finset Ω}

theorem eventMass_add_compl (S : Finset Ω) (q : ℝ) :
    A.eventMass q S + A.eventMass q Sᶜ = 1 := by
  unfold eventMass
  rw [Finset.sum_add_sum_compl, A.sum_prob]

theorem strictMono_eventMass (hs : S.Nonempty) (ht : Sᶜ.Nonempty)
    (sep : ∀ i ∈ S, ∀ j ∈ Sᶜ, log (A.Z j) < log (A.Z i)) :
    StrictMono (fun q => A.eventMass q S) := by
  intro p q hpq
  have h : A.eventMass p S * A.eventMass q Sᶜ <
      A.eventMass q S * A.eventMass p Sᶜ := by
    unfold eventMass
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty hs fun i hi => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty ht fun j hj => ?_
    unfold prob weight
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (A.total q), ← exp_add, ← exp_add]
    apply div_lt_div_of_pos_right _ (mul_pos (A.total_pos _) (A.total_pos _))
    exact exp_lt_exp.mpr (by nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr (sep i hi j hj))])
  rw [show A.eventMass q Sᶜ = 1 - A.eventMass q S by linarith [A.eventMass_add_compl S q],
    show A.eventMass p Sᶜ = 1 - A.eventMass p S by linarith [A.eventMass_add_compl S p]] at h
  dsimp
  nlinarith

/-- Any nonempty upper event separated in log partition function from its
nonempty complement has a unique real tilt giving it probability 1/2. -/
theorem half_center (hs : S.Nonempty) (ht : Sᶜ.Nonempty)
    (sep : ∀ i ∈ S, ∀ j ∈ Sᶜ, log (A.Z j) < log (A.Z i)) :
    ∃! q : ℝ, A.eventMass q S = 1 / 2 := by
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun k => log (A.Z k)) hs
  obtain ⟨j, hj, hmax⟩ := Sᶜ.exists_max_image (fun k => log (A.Z k)) ht
  let d := log (A.Z i) - log (A.Z j)
  have hd : 0 < d := sub_pos.mpr (sep i hi j hj)
  have gap (k : Ω) (hk : k ∈ S) (l : Ω) (hl : l ∈ Sᶜ) :
      d ≤ log (A.Z k) - log (A.Z l) := sub_le_sub (hmin k hk) (hmax l hl)
  have h₁ : 0 < A.eventMass 0 S := Finset.sum_pos (fun i _ => A.prob_pos _ i) hs
  have h₂ : 0 < A.eventMass 0 Sᶜ := Finset.sum_pos (fun i _ => A.prob_pos _ i) ht
  let u := min (A.eventMass 0 S) (A.eventMass 0 Sᶜ) / 2
  have hu : 0 < u := by unfold u; positivity
  have hu_le : u ≤ 1 := by
    unfold u
    linarith [min_le_left (A.eventMass 0 S) (A.eventMass 0 Sᶜ), A.eventMass_le_one 0 S]
  let D := -log u
  have hD : 0 ≤ D := neg_nonneg.mpr (log_nonpos hu.le hu_le)
  let t := D / d
  have hp : 0 ≤ t := div_nonneg hD hd.le
  have he : t * d = D := div_mul_cancel₀ _ hd.ne'
  have huD : exp (-D) = u := by simp [D, Real.exp_log hu]
  have lower := A.eventMass_compare S Sᶜ 0 (-t) D fun k hk l hl => by
    nlinarith [mul_le_mul_of_nonneg_left (gap k hk l hl) hp]
  have upper := A.eventMass_compare Sᶜ S 0 t D fun l hl k hk => by
    nlinarith [mul_le_mul_of_nonneg_left (gap k hk l hl) hp]
  rw [zero_add, huD] at lower upper
  have left : A.eventMass (-t) S ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ h₂
    exact lower.trans ((mul_le_of_le_one_right hu.le (A.eventMass_le_one 0 S)).trans
      (by unfold u; linarith [min_le_right (A.eventMass 0 S) (A.eventMass 0 Sᶜ)]))
  have right : A.eventMass t Sᶜ ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ h₁
    exact upper.trans ((mul_le_of_le_one_right hu.le (A.eventMass_le_one 0 Sᶜ)).trans
      (by unfold u; linarith [min_le_left (A.eventMass 0 S) (A.eventMass 0 Sᶜ)]))
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc (neg_le_self hp)
    (A.continuous_eventMass S).continuousOn
    (show (1/2 : ℝ) ∈ Set.Icc (A.eventMass (-t) S) (A.eventMass t S) from
      ⟨left, by linarith [A.eventMass_add_compl S t]⟩)
  exact ⟨q, hq, fun r hr => (A.strictMono_eventMass hs ht sep).injective (hr.trans hq.symm)⟩

end IsingGraphCovers.Ensemble
