module
public import IsingGraphCovers.Paper04.ConditionalCode

/-! A uniform power saving for arbitrary fixed matchings, including
families with very few free pairs. The scale is the original degree. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Finset
open scoped Classical Topology
variable {E : Type} [Fintype E] [DecidableEq E]

theorem restricted_moment {m R : ℕ} (hm : 1 ≤ (m:ℝ)) {δ : ℝ}
    (hr : (R:ℝ) * log (alphabet E) ≤ log m * δ)
    (A : Finset (Wiring E m)) (F : Wiring E m → ℝ)
    (h : ∀ w, 0 < F w → ∃ S, admissible A (reader R) S w ∧
      F w ≤ exp ((1-3*δ)*log m * S.card)) :
    ∑ w, F w ≤ (A.card:ℝ) * exp (2 * Fintype.card E * (m:ℝ)^(1-δ)) := by
  have hp : 0 < (m:ℝ) := by linarith
  let x := (m:ℝ)^(1-3*δ)
  let z := (m:ℝ)^(-δ)
  have hz : 0 < z := by unfold z; positivity
  have hx : 0 < x := by unfold x; positivity
  have dec (w : Wiring E m) (p : 0 < F w) :
      ∃ S, admissible A (reader R) S w ∧ F w ≤ x ^ S.card := by
    obtain ⟨S,t,e⟩ := h w p
    refine ⟨S,t, e.trans (le_of_eq ?_)⟩
    rw [show x = exp (log m * (1-3*δ)) from rpow_def_of_pos hp _,← exp_natCast_mul]
    congr 1
    ring
  have cost : (Fintype.card (Code E R):ℝ) * x / z ≤ (m:ℝ)^(1-δ) := by
    calc
      _ ≤ (m:ℝ)^δ * x / z := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (code_bound E hm hr) hx.le) hz.le
      _ = _ := by
        unfold x z
        rw [← rpow_add hp,← rpow_sub hp]
        congr 1
        ring
  have count := restricted_sum A _ F hx.le hz dec
  have hz' : (m:ℝ) * z = (m:ℝ)^(1-δ) := by
    rw [sub_eq_add_neg, rpow_add hp,rpow_one]
  apply count.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp, mul_assoc _ (m:ℝ) z,hz']
  linarith [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

theorem restricted_power (E : Type) [Fintype E] [DecidableEq E]
    {L b δ α c C : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (sl : L*b ≤ 1-3*δ)
    (hα : 0 < α) (hr : α*log (alphabet E) ≤ δ) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ q ∈ Set.Icc (0:ℝ) (L*log m),
      ∀ (A T : Finset (Wiring E m)) (X : Wiring E m → ℝ),
      (∀ w ∈ T, ∀ R : ℕ, 3 ≤ R → ∃ S, admissible A (reader R) S w ∧
        X w ≤ b*S.card + C*m*exp (-c*R)) →
      ∑ w ∈ T, exp (q*X w) ≤ (A.card:ℝ) *
        exp (L*C*exp c * (m:ℝ)^(1-α*c/2) + 2*Fintype.card E*(m:ℝ)^(1-δ)) := by
  filter_upwards [cutoff hα hc (alphabet E) (alphabet_ge E) 3,eventually_ge_atTop 1]
    with m hR hm q hq A T X input
  obtain ⟨R,h3,code,tail⟩ := hR
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  let B := L*C*exp c * (m:ℝ)^(1-α*c/2)
  let F := fun w => (if w ∈ T then exp (q*X w) else 0) / exp B
  have h := restricted_moment h1
    (code.trans (mul_le_mul_of_nonneg_left hr (log_nonneg h1))) A F
  have est : ∑ w, F w ≤ (A.card:ℝ) * exp (2*Fintype.card E*(m:ℝ)^(1-δ)) := by
    apply h
    intro w hw
    have hw' : w ∈ T := by by_contra e; simp [F,e] at hw
    obtain ⟨S,hs,u⟩ := input w hw' R h3
    refine ⟨S,hs,?_⟩
    unfold F
    rw [ite_eq_left hw',← exp_sub,exp_le_exp]
    have b1 : q*b ≤ (1-3*δ)*log m := by
      linarith [mul_le_mul_of_nonneg_right hq.2 hb,mul_le_mul_of_nonneg_right sl (log_nonneg h1)]
    have b2 : q * (C*m*exp (-c*R)) ≤ B := by
      calc
        _ ≤ (L*log m)*(C*m*exp (-c*R)) := mul_le_mul_of_nonneg_right hq.2 (by positivity)
        _ = L*C*(log m*m*exp (-c*R)) := by ring
        _ ≤ L*C*(exp c * (m:ℝ)^(1-α*c/2)) := mul_le_mul_of_nonneg_left tail (by positivity)
        _ = _ := by unfold B; ring
    linarith [mul_le_mul_of_nonneg_left u hq.1,
      mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) S.card)]
  unfold F at est
  rw [← Finset.sum_div,← sum_filter,filter_mem_eq_inter,univ_inter,
    div_le_iff₀ (exp_pos B),mul_assoc,mul_comm _ (exp B),← exp_add] at est
  exact est

end IsingGraphCovers.Hidden
