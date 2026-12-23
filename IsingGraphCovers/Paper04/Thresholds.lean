module

public import IsingGraphCovers.Paper04.Tetrahedron

/-! The sharp range for the weight comparison with two diamonds. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Thresholds
open Real Tetrahedron

variable {t : ℝ}

private theorem D_pos' (ht : 0 ≤ t) : 0 < 1 + 2 * t ^ 3 + t ^ 4 := by positivity
private theorem K_pos' (ht : 0 ≤ t) : 0 < 1 + 4 * t ^ 3 + 3 * t ^ 4 := by positivity

theorem exp_aDia (ht : 0 ≤ t) : exp (aDia t) = 1 + 2 * t ^ 3 + t ^ 4 :=
  exp_log (D_pos' ht)

theorem exp_aK4 (ht : 0 ≤ t) : exp (aK4 t) = 1 + 4 * t ^ 3 + 3 * t ^ 4 :=
  exp_log (K_pos' ht)

/-- The remaining four-cycle comparison in Lemma 2.1 (iv). -/
theorem two_diamonds_lt (ht : 0 < t) (ht' : t < 1) : 2*aDia t < aK4 t + aTri t := by
  rw [← exp_lt_exp, two_mul, exp_add, exp_add, exp_aK4 ht.le, exp_aDia ht.le,
    aTri, exp_log (by positivity)]
  have h : 0 < 1-t^4 := sub_pos.mpr (pow_lt_one₀ ht.le ht' (by decide))
  linarith only [show 0 < t^3 * (1+t) * (1-t^4) by positivity]

/-- Lemma 2.1 (iii), the identity behind the comparison with equal
leading terms: `e^{a_4} - e^{2a_◇} = t⁴(1 - [t(2+t)]²)`. -/
theorem exp_aK4_sub_exp_two_aDia (ht : 0 ≤ t) :
    exp (aK4 t) - exp (2 * aDia t) = t ^ 4 * (1 - (t * (2 + t)) ^ 2) := by
  rw [exp_aK4 ht, show 2 * aDia t = aDia t + aDia t by ring, exp_add, exp_aDia ht]
  ring

/-- For `t > 0`: `t(2+t) < 1 ↔ t < √2 - 1`. -/
theorem mul_two_add_lt_one_iff (ht : 0 < t) : t * (2 + t) < 1 ↔ t < √2 - 1 := by
  have h : t * (2 + t) < 1 ↔ (t + 1) ^ 2 < 2 := by constructor <;> intro h <;> nlinarith
  rw [h, show t < √2 - 1 ↔ t + 1 < √2 by constructor <;> intro h <;> linarith,
    Real.lt_sqrt (by linarith)]

/-- For `t > 0`: `t(2+t) = 1 ↔ t = √2 - 1`. -/
theorem mul_two_add_eq_one_iff (ht : 0 < t) : t * (2 + t) = 1 ↔ t = √2 - 1 := by
  have h : t * (2 + t) = 1 ↔ (t + 1) ^ 2 = 2 := by constructor <;> intro h <;> nlinarith
  rw [h, show t = √2 - 1 ↔ t + 1 = √2 by constructor <;> intro h <;> linarith]
  constructor
  · intro h2; rw [← h2, Real.sqrt_sq (by linarith)]
  · intro h2; rw [h2, Real.sq_sqrt (by norm_num)]

private theorem sign_core (ht : 0 < t) :
    (2 * aDia t < aK4 t ↔ t * (2 + t) < 1) ∧ (2 * aDia t = aK4 t ↔ t * (2 + t) = 1) := by
  have hD := aDia_pos ht
  have key := exp_aK4_sub_exp_two_aDia ht.le
  have h4 : 0 < t ^ 4 := by positivity
  have hs : 0 ≤ t * (2 + t) := by positivity
  constructor
  · rw [← exp_lt_exp]
    constructor
    · intro h
      have : 0 < t ^ 4 * (1 - (t * (2 + t)) ^ 2) := by linarith
      have : 0 < 1 - (t * (2 + t)) ^ 2 := (pos_iff_pos_of_mul_pos this).1 h4
      nlinarith
    · intro h
      have : 0 < 1 - (t * (2 + t)) ^ 2 := by nlinarith
      have : 0 < t ^ 4 * (1 - (t * (2 + t)) ^ 2) := mul_pos h4 this
      linarith
  · constructor
    · intro h
      rw [h, sub_self] at key
      have : 1 - (t * (2 + t)) ^ 2 = 0 := by
        rcases mul_eq_zero.1 key.symm with h0 | h0
        · exact absurd h0 h4.ne'
        · exact h0
      nlinarith
    · intro h
      rw [h] at key
      have : exp (aK4 t) = exp (2 * aDia t) := by linarith
      exact (exp_injective this).symm

/-- Lemma 2.1 (iii): for `t > 0`, `2a_◇ < a_4` holds **exactly** for
`t < √2 - 1`. -/
theorem two_aDia_lt_aK4_iff (ht : 0 < t) : 2 * aDia t < aK4 t ↔ t < √2 - 1 :=
  (sign_core ht).1.trans (mul_two_add_lt_one_iff ht)

/-- At the boundary `t = √2 - 1` the comparison is an equality: `2a_◇ = a_4`. -/
theorem two_aDia_eq_aK4_iff (ht : 0 < t) : 2 * aDia t = aK4 t ↔ t = √2 - 1 :=
  (sign_core ht).2.trans (mul_two_add_eq_one_iff ht)

theorem sqrt_two_sub_one_pos : 0 < √2 - 1 := by
  have : (1:ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

theorem sqrt_two_sub_one_lt_one : √2 - 1 < 1 := by
  have : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem two_aDia_eq_aK4_boundary : 2 * aDia (√2 - 1) = aK4 (√2 - 1) :=
  (two_aDia_eq_aK4_iff sqrt_two_sub_one_pos).2 rfl

/-- Outside the range (`t > √2 - 1`, any such `t`, including `t ≥ 1`):
`a_4 < 2a_◇`. -/
theorem aK4_lt_two_aDia (ht : √2 - 1 < t) : aK4 t < 2 * aDia t := by
  have ht0 : 0 < t := lt_trans sqrt_two_sub_one_pos ht
  rcases lt_trichotomy (aK4 t) (2 * aDia t) with h | h | h
  · exact h
  · exact absurd ((two_aDia_eq_aK4_iff ht0).1 h.symm) ht.ne'
  · exact absurd ((two_aDia_lt_aK4_iff ht0).1 h) (not_lt.2 ht.le)

/-- The comparison in Lemma 2.1 (iii) together with four consequences of (i) and (iv). -/
def IneqIII (t : ℝ) : Prop :=
  3 * aTri t < aK4 t ∧ 3 / 2 * aDia t < aK4 t ∧ 2 * aDia t < aK4 t ∧
    aDia t < 4 / 3 * aK4 t ∧ aTri t < 3 / 4 * aDia t

/-- All five comparisons hold in the range of Lemma 2.1 (iii). -/
theorem lem_ineq_iii (ht : 0 < t) (h : t < √2 - 1) : IneqIII t := by
  have ht1 : t < 1 := lt_trans h sqrt_two_sub_one_lt_one
  have h2 := (two_aDia_lt_aK4_iff ht).2 h
  have hDT := aDia_gt_two_aTri ht ht1
  have hT := aTri_pos ht
  have hD := aDia_pos ht
  refine ⟨?_, ?_, h2, ?_, ?_⟩ <;> linarith

/-- The exact range: for `0 < t < 1`, the inequalities in `IneqIII` hold
simultaneously iff `t < √2 - 1`. The four other than `2a_◇ < a_4` hold on all
of `(0,1)` (`aK4_gt_three_aTri`, `three_aDia_lt_two_aK4`, and (i)). -/
theorem lem_ineq_iii_iff (ht : 0 < t) : IneqIII t ↔ t < √2 - 1 :=
  ⟨fun h => (two_aDia_lt_aK4_iff ht).1 h.2.2.1, lem_ineq_iii ht⟩

/-- On `0 < t < 1` the remaining four inequalities in `IneqIII` hold everywhere. -/
theorem others_of_lt_one (ht : 0 < t) (ht1 : t < 1) :
    3 * aTri t < aK4 t ∧ 3 / 2 * aDia t < aK4 t ∧
      aDia t < 4 / 3 * aK4 t ∧ aTri t < 3 / 4 * aDia t := by
  have h3 := aK4_gt_three_aTri ht ht1
  have h32 := three_aDia_lt_two_aK4 ht ht1
  have hDT := aDia_gt_two_aTri ht ht1
  have hT := aTri_pos ht
  have hD := aDia_pos ht
  refine ⟨h3, ?_, ?_, ?_⟩ <;> linarith

end IsingGraphCovers.Thresholds
