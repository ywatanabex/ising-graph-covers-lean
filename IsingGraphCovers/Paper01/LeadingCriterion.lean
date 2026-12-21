module
public import IsingGraphCovers.Paper01.LeadingLaw
public import IsingGraphCovers.Paper01.ResidualCriterion

/-! A fixed-radius cut criterion for the leading term. Choose the radius
for a given accuracy before taking the large-cover limit. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open Hidden Ensemble

def LocalBound (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Prop :=
  ∃ b ≥ (0:ℝ), ∀ ε > (0:ℝ), ∃ R : ℕ, ∀ (m : ℕ) (w : Wiring E m),
    (G.lift w).support.Connected →
    G.gain J h pB w ≤ b * capacity G w R + ε*m

theorem small_power (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) (bd : LocalBound G J h pB) :
    ∃ s > (0:ℝ), Flat (connectedRate G J h pB s) := by
  obtain ⟨b,hb,loc⟩ := bd
  let s := (1/2)/(b+1)
  have hs : 0 < s := by unfold s; positivity
  have sb : s*b ≤ 1/2 := by
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨s,hs,fun ε he => ?_⟩
  obtain ⟨R,cut⟩ := loc _ (show 0 < (ε/2)/s by positivity)
  have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1,L.eventually (eventually_ge_atTop (6*R*log (alphabet E))),
    (L.const_mul_atTop (half_pos he)).eventually
      (eventually_ge_atTop ((2:ℝ)*Fintype.card E))] with m hm hR hd
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have lg := log_pos hm'
  have hm0 : 0 < (m:ℝ) := by linarith
  change (6:ℝ)*R*log (alphabet E) ≤ log m at hR
  change 2 * (Fintype.card E:ℝ) ≤ ε/2 * log m at hd
  let B := ε/2 * m * log m
  let f (w : Wiring E m) := if (G.lift w).support.Connected then
      exp ((s*log m) * G.gain J h pB w) else 0
  have u (w : Wiring E m) (hw : 0 < f w / exp B) :
      f w / exp B ≤ exp ((1-3*(1/6:ℝ))*log m * capacity G w R) := by
    have con : (G.lift w).support.Connected := by
      by_contra hn
      simp [f,hn] at hw
    rw [show f w = _ from ite_eq_left con,← exp_sub,exp_le_exp]
    have e : (s*log m)*((ε/2)/s*m) = B := by unfold B; field_simp
    have a : s*log m*b ≤ (1-3*(1/6:ℝ))*log m := by
      linarith [mul_le_mul_of_nonneg_right sb lg.le]
    have hcap : 0 ≤ (capacity G w R:ℝ) := Nat.cast_nonneg _
    linarith [mul_le_mul_of_nonneg_right a hcap,
      mul_le_mul_of_nonneg_left (cut m w con) (mul_pos hs lg).le]
  have bd' := moment_le G hm'.le (δ := 1/6) (R := R) (by linarith)
    (fun w => f w / exp B) u
  have lo := indicator_lower hc hr H (by omega : 0 < m) (mul_pos hs lg).le
  rw [connectedRate,div_le_iff₀ (mul_pos hm0 lg),log_le_iff_le_exp
    (lt_of_lt_of_le (by positivity) lo)]
  change mean Finset.univ f ≤ _
  unfold mean at *
  rw [← Finset.sum_div,div_right_comm,div_le_iff₀ (exp_pos B),← exp_add] at bd'
  refine bd'.trans (exp_le_exp.mpr ?_)
  have pw : (m:ℝ)^(1-1/6:ℝ) ≤ m := by
    simpa using rpow_le_rpow_of_exponent_le hm'.le (show (1-1/6:ℝ) ≤ 1 by norm_num)
  unfold B
  linarith [mul_le_mul_of_nonneg_left pw (show 0 ≤ (2:ℝ)*Fintype.card E by positivity),
    mul_le_mul_of_nonneg_right hd hm0.le]

end IsingGraphCovers.Orbits
