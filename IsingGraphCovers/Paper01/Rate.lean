module

public import IsingGraphCovers.Paper01.Coexistence
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Paper I, §4 (proof of Theorem A) and §§2.5–2.7: finite and one-variable
cores of the binomial count, the rate function and the complex zeros.

* `weight_eq` (Equation (4.1)): the weight of `l` common fixed points among
  `M` sheets for `r` independent permutations,
  `W_M(l) = C(M,l) (M)_l^{-r} = 1 / (l! (M)_l^{r-1})`.
* `rate`, `hasDerivAt_rate`, `hasDerivAt_rate_deriv` (§4.4): the rate
  `g_y(x) = r x - x log x + (r-1)(1-x) log(1-x) + a y x` has
  `g_y'(x) = a y - log x - (r-1) log(1-x)` and
  `g_y''(x) = (r x - 1)/(x (1 - x))` on `(0,1)`; `rate_eq_objective` identifies
  it with `Phase.objective r (r + a y)` (`Coexistence`).
* `single_log_max` (Lemma 2.9(a), the case `r = 1` used in
  §2.5): for `α > 0` the maximizer of `c x - α x log x` on `[0,1]` is unique and
  equals `min 1 (exp (c/α - 1))`.
* `twoPoint_zero_iff`, `twoPoint_deriv_ne_zero`, `twoPoint_zero_norm`
  (Lemma 2.11, Theorem A(e)): the limit function
  `e^{z p₋} + e^{z p₊}` with `j = p₊ - p₋ > 0` vanishes exactly at
  `z = (2k+1) π i / j`, every zero is simple, and the zeros nearest to `0` have
  modulus `π / j`; with `j = a(1 - x_r)` this is the constant
  `π/(a(1-x_r))` of Theorem A(e).

For the pressure large deviations and the passage from limiting to finite zeros,
see `PressureLDP` and `LocalZeros`. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Rate
open Real Set

/-! ### The weight of common fixed points -/

/-- **Equation (4.1).** For `l ≤ M` and `r ≥ 1`,
`C(M,l) / (M)_l^r = 1 / (l! (M)_l^{r-1})`. -/
theorem weight_eq {M l r : ℕ} (hl : l ≤ M) (hr : 1 ≤ r) :
    (M.choose l : ℝ) / (M.descFactorial l : ℝ) ^ r =
      1 / ((l.factorial : ℝ) * (M.descFactorial l : ℝ) ^ (r - 1)) := by
  have hd : (0 : ℝ) < M.descFactorial l := by
    exact_mod_cast Nat.descFactorial_pos.mpr hl
  have hf : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hdc : (M.descFactorial l : ℝ) = l.factorial * M.choose l := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M l
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hc : (M.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  simp only [Nat.add_sub_cancel]
  rw [hdc]
  field_simp
  ring

/-! ### The rate function `g_y` -/

/-- `g_y(x) = r x - x log x + (r-1)(1-x) log(1-x) + a y x`; here `c = a y`. -/
def rate (r c x : ℝ) : ℝ :=
  r * x - x * log x + (r - 1) * ((1 - x) * log (1 - x)) + c * x

theorem rate_eq_objective (r c x : ℝ) : rate r c x = Phase.objective r (r + c) x := by
  simp only [rate, Phase.objective, Phase.entropy]
  ring

theorem hasDerivAt_rate {r c x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rate r c) (c - log x - (r - 1) * log (1 - x)) x := by
  have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have hx0 : x ≠ 0 := hx.1.ne'
  have hxl := (hasDerivAt_id x).mul (hasDerivAt_log hx.1.ne')
  have hyl := ((hasDerivAt_id x).const_sub 1).mul
    (((hasDerivAt_id x).const_sub 1).log h1)
  have := ((((hasDerivAt_id x).const_mul r).sub hxl).add (hyl.const_mul (r - 1))).add
    ((hasDerivAt_id x).const_mul c)
  convert this using 1
  · funext y; simp [rate]
  · simp only [id]
    field_simp
    ring

theorem hasDerivAt_rate_deriv {r c x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => c - log y - (r - 1) * log (1 - y))
      ((r * x - 1) / (x * (1 - x))) x := by
  have h1 : (1 - x) ≠ 0 := by linarith [hx.2]
  have hx0 : x ≠ 0 := hx.1.ne'
  have := ((hasDerivAt_log hx.1.ne').const_sub c).sub
    ((((hasDerivAt_id x).const_sub 1).log h1).const_mul (r - 1))
  convert this using 1
  · funext y; simp only [Pi.sub_apply, id]
  · simp only [id]
    field_simp
    ring

/-- Critical points of `g_y` in `(0,1)`: `x (1-x)^{r-1} = e^{c}` (`c = a y`). -/
theorem rate_critical_iff {r c x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    c - log x - (r - 1) * log (1 - x) = 0 ↔ x * (1 - x) ^ (r - 1) = exp c := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hp : 0 < x * (1 - x) ^ (r - 1) := mul_pos hx.1 (rpow_pos_of_pos h1 _)
  rw [← exp_log hp, exp_eq_exp, log_mul hx.1.ne' (rpow_pos_of_pos h1 _).ne', log_rpow h1]
  constructor <;> intro h <;> linarith

/-! ### One logarithm: Lemma 2.9(a) -/

/-- **Lemma 2.9(a).** For `α > 0` and real `c`, the function
`c x - α x log x` has the unique maximizer `x* = min 1 (exp (c/α - 1))` on `[0,1]`. -/
theorem single_log_max {α c : ℝ} (hα : 0 < α) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : x ≠ min 1 (exp (c / α - 1))) :
    c * x - α * (x * log x) <
      c * min 1 (exp (c / α - 1)) - α * (min 1 (exp (c / α - 1)) * log (min 1 (exp (c / α - 1)))) := by
  set c' := c / α with hc'
  have hc : c = α * c' := by rw [hc']; field_simp
  rw [hc]
  -- reduce to `α = 1`
  suffices key : c' * x - x * log x <
      c' * min 1 (exp (c' - 1)) - min 1 (exp (c' - 1)) * log (min 1 (exp (c' - 1))) by
    nlinarith
  rcases le_or_gt (exp (c' - 1)) 1 with hle | hgt
  · -- interior (or boundary) maximizer `x* = exp (c' - 1)`
    rw [min_eq_right hle] at hne ⊢
    set s := exp (c' - 1)
    have hs : 0 < s := exp_pos _
    have hls : log s = c' - 1 := log_exp _
    rw [hls]
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0; simp; nlinarith
    · -- `x log (s/x) < s - x` for `x ≠ s`
      have ht : log (s / x) < s / x - 1 :=
        log_lt_sub_one_of_pos (div_pos hs h0) (by
          intro h; apply hne; field_simp at h; linarith)
      rw [log_div hs.ne' h0.ne', hls] at ht
      have := mul_lt_mul_of_pos_left ht h0
      have e : x * (s / x - 1) = s - x := by field_simp
      rw [e] at this
      nlinarith
  · rw [min_eq_left hgt.le] at hne ⊢
    simp only [log_one, mul_zero, sub_zero, mul_one]
    have hc1 : 1 < c' := by
      by_contra hc1
      have := exp_le_exp.mpr (show c' - 1 ≤ 0 by linarith)
      rw [exp_zero] at this
      linarith
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hne
    rcases hx.1.eq_or_lt with h0 | h0
    · subst h0; simp; linarith
    · -- `-x log x ≤ 1 - x`
      have ht : log (1 / x) ≤ 1 / x - 1 := log_le_sub_one_of_pos (by positivity)
      rw [log_div one_ne_zero h0.ne', log_one, zero_sub] at ht
      have := mul_le_mul_of_nonneg_left ht h0.le
      have e : x * (1 / x - 1) = 1 - x := by field_simp
      rw [e] at this
      nlinarith [mul_pos (sub_pos.mpr hc1) (sub_pos.mpr hx1)]

/-! ### Zeros of the two-point limit -/

open Complex in
/-- **Lemma 2.11, limit function.** For real `p₋ < p₊`,
`e^{z p₋} + e^{z p₊} = 0` iff `z = (2k+1) π i / (p₊ - p₋)` for some integer `k`. -/
theorem twoPoint_zero_iff {pm pp : ℝ} (hj : pm < pp) (z : ℂ) :
    cexp (z * pm) + cexp (z * pp) = 0 ↔
      ∃ k : ℤ, z = (2 * k + 1) * π * I / (pp - pm : ℝ) := by
  have hj' : ((pp - pm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hj).ne'
  have hpp : cexp (z * pp) = cexp (z * pm) * cexp (z * (pp - pm : ℝ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have step1 : cexp (z * pm) + cexp (z * pp) = 0 ↔ cexp (z * (pp - pm : ℝ)) = -1 := by
    rw [hpp, show ∀ a b : ℂ, a + a * b = a * (1 + b) from fun a b => by ring,
      mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
    constructor <;> intro h <;> linear_combination h
  have step2 : ∀ w : ℂ, cexp w = -1 ↔ cexp (w - π * I) = 1 := by
    intro w
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    constructor <;> intro h <;> linear_combination -h
  rw [step1, step2, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp
    linear_combination hn
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp
    ring

open Complex in
/-- Every zero of `e^{z p₋} + e^{z p₊}` is simple. -/
theorem twoPoint_deriv_ne_zero {pm pp : ℝ} (hj : pm < pp) {z : ℂ}
    (hz : cexp (z * pm) + cexp (z * pp) = 0) :
    (pm : ℂ) * cexp (z * pm) + pp * cexp (z * pp) ≠ 0 := by
  have hp : cexp (z * pp) = -cexp (z * pm) := by linear_combination hz
  rw [hp]
  have : (pm : ℂ) * cexp (z * pm) + pp * -cexp (z * pm) = (pm - pp : ℝ) * cexp (z * pm) := by
    push_cast; ring
  rw [this]
  exact mul_ne_zero (by exact_mod_cast (sub_neg.mpr hj).ne) (Complex.exp_ne_zero _)

open Complex in
/-- The zeros of `e^{z p₋} + e^{z p₊}` have modulus at least `π / (p₊ - p₋)`,
with equality at `z = ± π i / (p₊ - p₋)`. In Theorem A(e), `j = a(1 - x_r)`
and `M 𝔡_M → π/(a(1-x_r))`. -/
theorem twoPoint_zero_norm {pm pp : ℝ} (hj : pm < pp) {z : ℂ}
    (hz : cexp (z * pm) + cexp (z * pp) = 0) : π / (pp - pm) ≤ ‖z‖ := by
  obtain ⟨k, rfl⟩ := (twoPoint_zero_iff hj z).mp hz
  have hjp : 0 < pp - pm := sub_pos.mpr hj
  have h1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
    have : (1 : ℤ) ≤ |2 * k + 1| := by
      rcases le_or_gt 0 (2 * k + 1) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast this
  have hn : ‖(2 * (k : ℂ) + 1) * π * I / (pp - pm : ℝ)‖ = |2 * (k : ℝ) + 1| * π / (pp - pm) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg hjp.le]
    congr 2
    rw [show (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  apply div_le_div_of_nonneg_right _ hjp.le
  nlinarith [pi_pos]

open Complex in
theorem twoPoint_zero_first {pm pp : ℝ} (hj : pm < pp) :
    cexp ((π * I / (pp - pm : ℝ)) * pm) + cexp ((π * I / (pp - pm : ℝ)) * pp) = 0 :=
  (twoPoint_zero_iff hj _).mpr ⟨0, by simp⟩

end IsingGraphCovers.Rate
