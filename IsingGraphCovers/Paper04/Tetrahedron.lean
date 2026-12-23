module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Logarithmic weights, threshold ordering and the connected stationary equation. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Set

/-- Weight of an isolated triangle. -/
def aTri (t : ℝ) : ℝ := log (1 + t ^ 3)
/-- Weight of a diamond (`K₄` minus an edge). -/
def aDia (t : ℝ) : ℝ := log (1 + 2 * t ^ 3 + t ^ 4)
/-- Weight of a tetrahedral component. -/
def aK4 (t : ℝ) : ℝ := log (1 + 4 * t ^ 3 + 3 * t ^ 4)

section Weights
variable {t : ℝ}

private theorem nlog (n : ℕ) (x : ℝ) : (n : ℝ) * log x = log (x ^ n) := (Real.log_pow x n).symm

private theorem T_pos (ht : 0 < t) : 0 < 1 + t ^ 3 := by positivity
private theorem D_pos (ht : 0 < t) : 0 < 1 + 2 * t ^ 3 + t ^ 4 := by positivity
private theorem K_pos (ht : 0 < t) : 0 < 1 + 4 * t ^ 3 + 3 * t ^ 4 := by positivity

theorem aTri_pos (ht : 0 < t) : 0 < aTri t := log_pos (by have := pow_pos ht 3; linarith)

theorem aDia_pos (ht : 0 < t) : 0 < aDia t :=
  log_pos (by have := pow_pos ht 3; have := pow_pos ht 4; linarith)

theorem aK4_pos (ht : 0 < t) : 0 < aK4 t :=
  log_pos (by have := pow_pos ht 3; have := pow_pos ht 4; linarith)

/-- Lemma 2.1 (i): `a_◇ > 2a_△`, from `e^{a_◇} - e^{2a_△} = t⁴ - t⁶`. -/
theorem aDia_gt_two_aTri (ht : 0 < t) (ht1 : t < 1) : 2 * aTri t < aDia t := by
  unfold aTri aDia
  rw [show (2:ℝ) * log (1 + t ^ 3) = ((2:ℕ):ℝ) * log (1 + t ^ 3) by norm_num, nlog]
  apply log_lt_log (pow_pos (T_pos ht) 2)
  have h4 := pow_pos ht 4
  nlinarith [mul_pos h4 (mul_pos (sub_pos.2 ht1) (by linarith : (0:ℝ) < 1 + t))]

/-- Lemma 2.1 (iv): `a_4 > 3a_△`, from
`e^{a_4} - e^{3a_△} = t³(1-t)(1+t)²(t³-t²+2t+1)`. -/
theorem aK4_gt_three_aTri (ht : 0 < t) (ht1 : t < 1) : 3 * aTri t < aK4 t := by
  unfold aTri aK4
  rw [show (3:ℝ) * log (1 + t ^ 3) = ((3:ℕ):ℝ) * log (1 + t ^ 3) by norm_num, nlog]
  apply log_lt_log (pow_pos (T_pos ht) 3)
  have hq : 0 < t ^ 3 - t ^ 2 + 2 * t + 1 := by nlinarith [sq_nonneg t]
  have key : 1 + 4 * t ^ 3 + 3 * t ^ 4 - (1 + t ^ 3) ^ 3 =
      t ^ 3 * (1 - t) * (1 + t) ^ 2 * (t ^ 3 - t ^ 2 + 2 * t + 1) := by ring
  have : 0 < t ^ 3 * (1 - t) * (1 + t) ^ 2 * (t ^ 3 - t ^ 2 + 2 * t + 1) := by
    have : 0 < 1 - t := by linarith
    positivity
  linarith

/-- Lemma 2.1 (iv): `a_4 > (3/2)a_◇`, from
`e^{2a_4} - e^{3a_◇} = t³(1-t)(1+t)³(t⁵+4t⁴+4t³+2t²-t+2)`. -/
theorem three_aDia_lt_two_aK4 (ht : 0 < t) (ht1 : t < 1) : 3 * aDia t < 2 * aK4 t := by
  unfold aDia aK4
  rw [show (3:ℝ) * log (1 + 2 * t ^ 3 + t ^ 4) = ((3:ℕ):ℝ) * log (1 + 2 * t ^ 3 + t ^ 4) by norm_num,
    show (2:ℝ) * log (1 + 4 * t ^ 3 + 3 * t ^ 4) = ((2:ℕ):ℝ) * log (1 + 4 * t ^ 3 + 3 * t ^ 4) by norm_num,
    nlog, nlog]
  apply log_lt_log (pow_pos (D_pos ht) 3)
  have hq : 0 < t ^ 5 + 4 * t ^ 4 + 4 * t ^ 3 + 2 * t ^ 2 - t + 2 := by
    nlinarith [pow_pos ht 5, pow_pos ht 4, pow_pos ht 3, pow_pos ht 2]
  have key : (1 + 4 * t ^ 3 + 3 * t ^ 4) ^ 2 - (1 + 2 * t ^ 3 + t ^ 4) ^ 3 =
      t ^ 3 * (1 - t) * (1 + t) ^ 3 * (t ^ 5 + 4 * t ^ 4 + 4 * t ^ 3 + 2 * t ^ 2 - t + 2) := by
    ring
  have : 0 < t ^ 3 * (1 - t) * (1 + t) ^ 3 *
      (t ^ 5 + 4 * t ^ 4 + 4 * t ^ 3 + 2 * t ^ 2 - t + 2) := by
    have : 0 < 1 - t := by linarith
    positivity
  linarith

/-- The inequality `3/a_4 < 1/(a_◇ - a_△)` of the proof of the coexistence center theorem,
in the form `3(a_◇ - a_△) < a_4`. Valid for all `t > 0`, `t ≠ 1`:
`e^{a_4+3a_△} - e^{3a_◇} = t³(t-1)²(1+t)³(3t⁵+3t²-t+1)`. -/
theorem three_aDia_lt_aK4_add (ht : 0 < t) (ht1 : t ≠ 1) :
    3 * aDia t < aK4 t + 3 * aTri t := by
  unfold aTri aDia aK4
  rw [show (3:ℝ) * log (1 + 2 * t ^ 3 + t ^ 4) = ((3:ℕ):ℝ) * log (1 + 2 * t ^ 3 + t ^ 4) by norm_num,
    show (3:ℝ) * log (1 + t ^ 3) = ((3:ℕ):ℝ) * log (1 + t ^ 3) by norm_num,
    nlog, nlog, ← log_mul (K_pos ht).ne' (pow_pos (T_pos ht) 3).ne']
  apply log_lt_log (pow_pos (D_pos ht) 3)
  have hq : 0 < 3 * t ^ 5 + 3 * t ^ 2 - t + 1 := by
    nlinarith [pow_pos ht 5, sq_nonneg (t - 1/6)]
  have key : (1 + 4 * t ^ 3 + 3 * t ^ 4) * (1 + t ^ 3) ^ 3 - (1 + 2 * t ^ 3 + t ^ 4) ^ 3 =
      t ^ 3 * (t - 1) ^ 2 * (1 + t) ^ 3 * (3 * t ^ 5 + 3 * t ^ 2 - t + 1) := by ring
  have : 0 < t ^ 3 * (t - 1) ^ 2 * (1 + t) ^ 3 * (3 * t ^ 5 + 3 * t ^ 2 - t + 1) := by
    have : 0 < (t - 1) ^ 2 := by
      have : t - 1 ≠ 0 := sub_ne_zero.2 ht1
      positivity
    positivity
  linarith

/-- The four thresholds, for every `0 < t < 1`:
`2/(a_4-a_△) < 3/a_4 < 1/(a_◇-a_△) < 2/a_◇`. -/
theorem thresholds_chain (ht : 0 < t) (ht1 : t < 1) :
    2 / (aK4 t - aTri t) < 3 / aK4 t ∧ 3 / aK4 t < 1 / (aDia t - aTri t) ∧
      1 / (aDia t - aTri t) < 2 / aDia t := by
  have h3 := aK4_gt_three_aTri ht ht1
  have h2 := aDia_gt_two_aTri ht ht1
  have hc := three_aDia_lt_aK4_add ht ht1.ne
  have hT := aTri_pos ht
  have hD := aDia_pos ht
  have hK := aK4_pos ht
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) hK]; linarith
  · rw [div_lt_div_iff₀ hK (by linarith)]; linarith
  · rw [div_lt_div_iff₀ (by linarith) hD]; linarith

/-- Lemma 2.1 (ii) for `0 < t ≤ 1/2`:
`a_4 > 4a_△`. Here `e^{a_4} - e^{4a_△} = -t⁴(1+t)²(t⁶-2t⁵+3t⁴-3t²+6t-3)`. -/
theorem aK4_gt_four_aTri (ht : 0 < t) (ht2 : t ≤ 1 / 2) : 4 * aTri t < aK4 t := by
  unfold aTri aK4
  rw [show (4:ℝ) * log (1 + t ^ 3) = ((4:ℕ):ℝ) * log (1 + t ^ 3) by norm_num, nlog]
  apply log_lt_log (pow_pos (T_pos ht) 4)
  have hq : t ^ 6 - 2 * t ^ 5 + 3 * t ^ 4 - 3 * t ^ 2 + 6 * t - 3 < 0 := by
    have h1 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have h4 : t ^ 4 ≤ 1 / 16 := by nlinarith
    have h6 : t ^ 6 ≤ 1 / 64 := by nlinarith [pow_pos ht 2, pow_pos ht 4]
    nlinarith [pow_pos ht 5, pow_pos ht 2]
  have key : 1 + 4 * t ^ 3 + 3 * t ^ 4 - (1 + t ^ 3) ^ 4 =
      -(t ^ 4 * (1 + t) ^ 2 * (t ^ 6 - 2 * t ^ 5 + 3 * t ^ 4 - 3 * t ^ 2 + 6 * t - 3)) := by
    ring
  have : 0 < t ^ 4 * (1 + t) ^ 2 := by positivity
  nlinarith

/-- Lemma 2.1 (ii) fails on part of `0 < t < 1`: at `t = 4/5`, `a_4 < 4a_△`. -/
theorem aK4_lt_four_aTri_of_four_fifths : aK4 (4 / 5) < 4 * aTri (4 / 5) := by
  unfold aTri aK4
  rw [show (4:ℝ) * log (1 + (4/5:ℝ) ^ 3) = ((4:ℕ):ℝ) * log (1 + (4/5:ℝ) ^ 3) by norm_num, nlog]
  apply log_lt_log (by norm_num)
  norm_num

/-- The triangle-variable thresholds of the introduction,
`σ = a_△λ`: `2a_△/(a_4-a_△) < 2/3` and `3a_△/a_4 < 3/4`, for `0 < t ≤ 1/2`. -/
theorem s_thresholds (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    aTri t * (2 / (aK4 t - aTri t)) < 2 / 3 ∧ aTri t * (3 / aK4 t) < 3 / 4 := by
  have h4 := aK4_gt_four_aTri ht ht2
  have hT := aTri_pos ht
  have hK := aK4_pos ht
  constructor
  · rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  · rw [mul_div_assoc', div_lt_div_iff₀ hK (by norm_num)]; linarith

end Weights

section Stationary

/-- `x = 6p/(1+5p)`: fraction of vertices in diamonds as a function of `p`. -/
def xOfP (p : ℝ) : ℝ := 6 * p / (1 + 5 * p)
/-- The inverse change of variables `p = x/(6-5x)`. -/
def pOfX (x : ℝ) : ℝ := x / (6 - 5 * x)

variable {p x : ℝ}

theorem xOfP_mem (hp : p ∈ Ioo (0:ℝ) 1) : xOfP p ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hp
  unfold xOfP
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

theorem pOfX_mem (hx : x ∈ Ioo (0:ℝ) 1) : pOfX x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  unfold pOfX
  constructor
  · exact div_pos h0 (by linarith)
  · rw [div_lt_one (by linarith)]; linarith

theorem pOfX_xOfP (hp : 0 ≤ p) : pOfX (xOfP p) = p := by
  unfold pOfX xOfP
  have : (1 + 5 * p) ≠ 0 := by linarith
  field_simp
  ring

theorem xOfP_pOfX (hx : x < 1) : xOfP (pOfX x) = x := by
  unfold pOfX xOfP
  have h : (6 - 5 * x) ≠ 0 := by linarith
  have e : 1 + 5 * (x / (6 - 5 * x)) = 6 / (6 - 5 * x) := by field_simp; ring
  rw [e, mul_div_assoc', div_div_div_cancel_right₀ h]
  ring

theorem xOfP_strictMonoOn : StrictMonoOn xOfP (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  unfold xOfP
  rw [div_lt_div_iff₀ (by linarith [ha.1]) (by linarith [hb.1])]
  nlinarith

/-- `p ↦ 6p/(1+5p)` is a bijection of `(0,1)` onto itself. -/
theorem bijOn_xOfP : BijOn xOfP (Ioo (0:ℝ) 1) (Ioo (0:ℝ) 1) :=
  ⟨fun _ hp => xOfP_mem hp, xOfP_strictMonoOn.injOn,
    fun x hx => ⟨pOfX x, pOfX_mem hx, xOfP_pOfX hx.2⟩⟩

/-- `1-x = (1-p)/(1+5p)`, `x/6 = p/(1+5p)`, `1-5x/6 = 1/(1+5p)`, hence
`6(1-x)⁴/(x(1-5x/6)⁵) = (1-p)⁴(1+5p)²/p`. -/
theorem ratio_eq (hp : 0 < p) :
    6 * (1 - xOfP p) ^ 4 / (xOfP p * (1 - 5 * xOfP p / 6) ^ 5) =
      (1 - p) ^ 4 * (1 + 5 * p) ^ 2 / p := by
  unfold xOfP
  have h5 : (1 + 5 * p) ≠ 0 := by linarith
  have e1 : 1 - 6 * p / (1 + 5 * p) = (1 - p) / (1 + 5 * p) := by field_simp; ring
  have e2 : 1 - 5 * (6 * p / (1 + 5 * p)) / 6 = 1 / (1 + 5 * p) := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- The connected stationary equation: for `x ∈ (0,1)` and `p = x/(6-5x)`, the first-order
condition `c + log(6(1-x)⁴/(x(1-5x/6)⁵)) = 0` (with `c = a_◇ y`) is equivalent to
`p = e^c (1-p)⁴ (1+5p)²`. -/
theorem stationary_iff (c : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    c + log (6 * (1 - x) ^ 4 / (x * (1 - 5 * x / 6) ^ 5)) = 0 ↔
      pOfX x = exp c * (1 - pOfX x) ^ 4 * (1 + 5 * pOfX x) ^ 2 := by
  have hp := pOfX_mem hx
  set p := pOfX x
  have hxp : x = xOfP p := (xOfP_pOfX hx.2).symm
  rw [hxp, ratio_eq hp.1]
  have hA : 0 < (1 - p) ^ 4 * (1 + 5 * p) ^ 2 := by
    have : 0 < 1 - p := by linarith [hp.2]
    have : 0 < 1 + 5 * p := by linarith [hp.1]
    positivity
  rw [add_eq_zero_iff_eq_neg, log_div hA.ne' hp.1.ne']
  constructor
  · intro h
    have : log p = c + log ((1 - p) ^ 4 * (1 + 5 * p) ^ 2) := by linarith
    calc p = exp (log p) := (exp_log hp.1).symm
      _ = _ := by rw [this, exp_add, exp_log hA, mul_assoc]
  · intro h
    have := congrArg log h
    rw [mul_assoc, log_mul (exp_pos c).ne' hA.ne', log_exp] at this
    linarith

/-- The stationarity function `φ(p) = log p - 4 log(1-p) - 2 log(1+5p)`;
`p = e^c(1-p)⁴(1+5p)²` iff `φ(p) = c` on `(0,1)`. -/
def phi (p : ℝ) : ℝ := log p - 4 * log (1 - p) - 2 * log (1 + 5 * p)

theorem phi_eq_iff (c : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    phi p = c ↔ p = exp c * (1 - p) ^ 4 * (1 + 5 * p) ^ 2 := by
  have h1 : 0 < 1 - p := by linarith [hp.2]
  have h5 : 0 < 1 + 5 * p := by linarith [hp.1]
  have hA : 0 < (1 - p) ^ 4 * (1 + 5 * p) ^ 2 := by positivity
  have hlog : log ((1 - p) ^ 4 * (1 + 5 * p) ^ 2) = 4 * log (1 - p) + 2 * log (1 + 5 * p) := by
    rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; norm_num
  unfold phi
  constructor
  · intro h
    calc p = exp (log p) := (exp_log hp.1).symm
      _ = exp (c + log ((1 - p) ^ 4 * (1 + 5 * p) ^ 2)) := by rw [hlog]; congr 1; linarith
      _ = _ := by rw [exp_add, exp_log hA, mul_assoc]
  · intro h
    have := congrArg log h
    rw [mul_assoc, log_mul (exp_pos c).ne' hA.ne', log_exp, hlog] at this
    linarith

/-- `φ'(p) = 1/p + 4/(1-p) - 10/(1+5p) = ((1-p)² + 24p²)/(p(1-p)(1+5p))`. -/
theorem hasDerivAt_phi (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt phi (((1 - p) ^ 2 + 24 * p ^ 2) / (p * (1 - p) * (1 + 5 * p))) p := by
  have h0 := hp.1
  have h1 : 1 - p ≠ 0 := by linarith [hp.2]
  have h5 : 1 + 5 * p ≠ 0 := by linarith
  have d1 := hasDerivAt_log h0.ne'
  have d2 := (((hasDerivAt_id p).const_sub 1).log h1).const_mul 4
  have d3 := ((((hasDerivAt_id p).const_mul 5).const_add 1).log h5).const_mul 2
  have := (d1.sub d2).sub d3
  convert this using 1
  · funext y; simp only [phi, Pi.sub_apply, id]
  · simp only [id]; field_simp; ring

theorem phi_deriv_pos (hp : p ∈ Ioo (0:ℝ) 1) :
    0 < ((1 - p) ^ 2 + 24 * p ^ 2) / (p * (1 - p) * (1 + 5 * p)) := by
  have h0 := hp.1
  have h1 : 0 < 1 - p := by linarith [hp.2]
  have : 0 < 24 * p ^ 2 := by positivity
  apply div_pos (by positivity) (by positivity)

theorem phi_strictMonoOn : StrictMonoOn phi (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · exact fun p hp => (hasDerivAt_phi hp).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    rw [(hasDerivAt_phi hp).deriv]
    exact phi_deriv_pos hp

/-- For every real `c` (`= a_◇ y`) the stationarity equation
`p = e^c (1-p)⁴ (1+5p)²` has exactly one solution `p ∈ (0,1)`. -/
theorem existsUnique_stationary (c : ℝ) :
    ∃! p, p ∈ Ioo (0:ℝ) 1 ∧ p = exp c * (1 - p) ^ 4 * (1 + 5 * p) ^ 2 := by
  -- endpoints `a` (where `φ < c`) and `b` (where `φ > c`)
  set a : ℝ := min (1 / 2) (exp (c - 5)) with ha
  set b : ℝ := max (1 / 2) (1 - exp (-(|c| + 3))) with hb
  have ha0 : 0 < a := lt_min (by norm_num) (exp_pos _)
  have ha2 : a ≤ 1 / 2 := min_le_left _ _
  have hb2 : 1 / 2 ≤ b := le_max_left _ _
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith [exp_pos (-(|c| + 3))])
  have hl2 : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hphia : phi a < c := by
    unfold phi
    have hl : log a ≤ c - 5 := by
      rw [← log_exp (c - 5)]; exact log_le_log ha0 (min_le_right _ _)
    have h1 : -log (1 - a) ≤ log 2 := by
      rw [← log_inv]; apply log_le_log (by rw [inv_pos]; linarith)
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h5 : 0 ≤ log (1 + 5 * a) := log_nonneg (by linarith)
    linarith
  have hphib : c < phi b := by
    unfold phi
    have hl : log (1 / 2) ≤ log b := log_le_log (by norm_num) hb2
    have h1 : log (1 - b) ≤ -(|c| + 3) := by
      rw [← log_exp (-(|c| + 3))]
      exact log_le_log (by linarith)
        (by linarith [le_max_right (1/2:ℝ) (1 - exp (-(|c| + 3)))])
    have h5 : log (1 + 5 * b) ≤ 5 := by
      have := log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + 5 * b); linarith
    have hl2' : log (1 / 2) = -log 2 := by rw [one_div, log_inv]
    have hc := le_abs_self c
    have hc0 := abs_nonneg c
    linarith
  have hcont : ContinuousOn phi (Icc a b) := fun p hp =>
    (hasDerivAt_phi ⟨by linarith [hp.1], by linarith [hp.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hpc⟩ := intermediate_value_Icc (by linarith) hcont ⟨hphia.le, hphib.le⟩
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  refine ⟨p, ⟨hpI, (phi_eq_iff c hpI).1 hpc⟩, ?_⟩
  rintro q ⟨hq, hqe⟩
  exact phi_strictMonoOn.injOn hq hpI (((phi_eq_iff c hq).2 hqe).trans hpc.symm)

/-- `(g^con_y)'` on `(0,1)`, written as a sum of logarithms (`c = a_◇ y`). -/
def gconDeriv (c x : ℝ) : ℝ :=
  c + log 6 + 4 * log (1 - x) - log x - 5 * log (1 - 5 * x / 6)

theorem gconDeriv_eq (c : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    gconDeriv c x = c + log (6 * (1 - x) ^ 4 / (x * (1 - 5 * x / 6) ^ 5)) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h6 : 0 < 1 - 5 * x / 6 := by linarith [hx.2]
  unfold gconDeriv
  rw [log_div (by positivity) (by have := hx.1; positivity), log_mul (by norm_num) (by positivity),
    log_mul hx.1.ne' (by positivity), Real.log_pow, Real.log_pow]
  push_cast; ring

/-- Connected curvature: `(g^con_y)''(x) = (-6+12x-10x²)/(x(1-x)(6-5x))`. -/
theorem hasDerivAt_gconDeriv (c : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (gconDeriv c) ((-6 + 12 * x - 10 * x ^ 2) / (x * (1 - x) * (6 - 5 * x))) x := by
  have h0 := hx.1
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h6 : 1 - 5 * x / 6 ≠ 0 := by linarith [hx.2]
  have h6' : 6 - 5 * x ≠ 0 := by linarith [hx.2]
  have d2 := (((hasDerivAt_id x).const_sub 1).log h1).const_mul 4
  have d3 := hasDerivAt_log h0.ne'
  have d4 := ((((hasDerivAt_id x).const_mul 5).div_const 6 |>.const_sub 1).log h6).const_mul 5
  have := (((hasDerivAt_const x (c + log 6)).add d2).sub d3).sub d4
  convert this using 1
  · funext y; simp [gconDeriv]
  · simp only [id]
    rw [show (1:ℝ) - 5 * x / 6 = (6 - 5 * x) / 6 by ring]
    have h1' : (1:ℝ) - x ≠ 0 := h1
    field_simp
    have h6'' : (6:ℝ) - x * 5 ≠ 0 := by linarith [hx.2]
    field_simp
    ring

/-- Strict concavity: the numerator `-6+12x-10x²` has negative discriminant. -/
theorem gconDeriv_deriv_neg (hx : x ∈ Ioo (0:ℝ) 1) :
    (-6 + 12 * x - 10 * x ^ 2) / (x * (1 - x) * (6 - 5 * x)) < 0 := by
  have h0 := hx.1
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h6 : 0 < 6 - 5 * x := by linarith [hx.2]
  apply div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (x - 3/5)]) (by positivity)

end Stationary

end IsingGraphCovers.Tetrahedron
