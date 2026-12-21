module
public import IsingGraphCovers.Paper01.ShortPaths

/-! An exponential moment estimate at any slope strictly below one. The cutoff
is logarithmic and the error exponent is uniform in the number of hidden inputs. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set
open scoped Topology Classical

variable {V E : Type} [Fintype E] [DecidableEq E]
def alphabet (E : Type) [Fintype E] : ℝ :=
  Fintype.card (Option (E × Bool))

theorem alphabet_ge (E : Type) [Fintype E] : 1 ≤ alphabet E := by
  simp [alphabet]

omit [DecidableEq E] in
theorem code_bound (E : Type) [Fintype E] {m R : ℕ} (hm : 1 ≤ (m:ℝ)) {δ : ℝ}
    (hr : (R:ℝ) * log (alphabet E) ≤ log m * δ) :
    (Fintype.card (Code E R) : ℝ) ≤ (m:ℝ)^δ := by
  have hp : 0 < (m:ℝ) := by linarith
  have hb : 0 < alphabet E := by linarith [alphabet_ge E]
  unfold Code
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow, rpow_def_of_pos hp]
  change alphabet E ^ R ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_pow]
  exact hr

theorem moment_le (G : Graph V E) {m R : ℕ} (hm : 1 ≤ (m:ℝ)) {δ : ℝ}
    (hr : (R:ℝ) * log (alphabet E) ≤ log m * δ)
    (F : Wiring E m → ℝ)
    (h : ∀ w, 0 < F w →
      F w ≤ exp ((1-3*δ)*log m * capacity G w R)) :
    Residual.mean Finset.univ F ≤
      exp (2 * Fintype.card E * (m:ℝ)^(1-δ)) := by
  have hp : 0 < (m:ℝ) := by linarith
  let x := (m:ℝ)^(1-3*δ)
  let z := (m:ℝ)^(-δ)
  have hz : 0 < z := by unfold z; positivity
  have hx : 0 < x := by unfold x; positivity
  have dec (w : Wiring E m) (p : 0 < F w) :
      ∃ S, Reads (reader R) S w ∧ F w ≤ x ^ S.card := by
    obtain ⟨S,t,e⟩ := attained G w R
    refine ⟨S,t.reads, (h w p).trans (le_of_eq ?_)⟩
    rw [e,show x = exp (log m * (1-3*δ)) from rpow_def_of_pos hp _,← exp_natCast_mul]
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
  have count := exponential_bound _ F hx.le hz dec
  have hz' : (m:ℝ) * z = (m:ℝ)^(1-δ) := by
    rw [sub_eq_add_neg, rpow_add hp,rpow_one]
  have hc : (Fintype.card (Wiring E m):ℝ) = Residual.denom (Fintype.card E) m := by
    rw [Wiring.count,Nat.cast_pow]; rfl
  rw [Residual.mean,div_le_iff₀ (Residual.denom_pos ..),mul_comm,← hc]
  apply count.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp, mul_assoc _ (m:ℝ) z,hz']
  linarith [mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

/-- The discarded term m log m exp(-cR) is sublinear by a power. -/
theorem cutoff {α c : ℝ} (ha : 0 < α) (hc : 0 < c) (B : ℝ)
    (hB : 1 ≤ B) (R₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ R ≥ R₀,
      (R:ℝ)*log B ≤ log m * (α*log B) ∧
      log m * m * exp (-c*R) ≤ exp c * (m:ℝ)^(1-α*c/2) := by
  have grow := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have small := (isLittleO_log_rpow_atTop (show 0 < α*c/2 by positivity)).tendsto_div_nhds_zero
  filter_upwards [grow.eventually (eventually_ge_atTop ((R₀:ℝ)/α)),
    (small.comp tendsto_natCast_atTop_atTop).eventually_lt_const one_pos,
    eventually_ge_atTop 1] with m h hlog hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have h0 := log_nonneg h1
  let R := ⌊log m * α⌋₊
  change (R₀:ℝ)/α ≤ log m at h
  refine ⟨R,Nat.le_floor ((div_le_iff₀ ha).mp h),?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (log_nonneg hB)
  have hlo : log m * α < R + (1:ℝ) := Nat.lt_floor_add_one _
  have expbd : exp (-c*R) ≤ exp c * (m:ℝ)^(-α*c) := by
    rw [rpow_def_of_pos hp,← exp_add,exp_le_exp]
    nlinarith [mul_lt_mul_of_pos_left hlo hc]
  change log m / (m:ℝ)^(α*c/2) < 1 at hlog
  have hlog' := ((div_lt_one (by positivity)).mp hlog).le
  calc
    _ ≤ (m:ℝ)^(α*c/2) * m * (exp c * (m:ℝ)^(-α*c)) := by gcongr
    _ = exp c * ((m:ℝ)^(α*c/2) * (m:ℝ)^(1:ℝ) * (m:ℝ)^(-α*c)) := by rw [rpow_one]; ring
    _ = _ := by rw [← rpow_add hp,← rpow_add hp]; ring_nf

end IsingGraphCovers.Hidden
