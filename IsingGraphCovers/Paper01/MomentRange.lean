module
public import IsingGraphCovers.Paper01.ConnectedMass

/-! Real limsups of the centered moments of all and connected covers. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

def cap (_G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) :=
  Fintype.card V * log 2 + ((∑ e, |J e|) + ∑ v, |h v|) - pB

omit [DecidableEq E] in
theorem log_bound (w : Wiring E m) :
    log (G.coverZ J h w) - m*pB ≤ m * cap G J h pB := by
  let B := (∑ e, |J e|) + ∑ v, |h v|
  have a (x : ℝ) (s : Bool) : x * sign s ≤ |x| := by
    cases s <;> simp [sign,le_abs_self,neg_le_abs]
  have b (x : ℝ) (s t : Bool) : x * sign s * sign t ≤ |x| := by
    apply (a _ t).trans
    cases s <;> simp [sign]
  have c (s : Spin (V × Fin m)) :
      (G.lift w).interaction (fun e => J e.1) s + (∑ v, h v.1 * sign (s v)) ≤ m * B := by
    apply le_trans (b := (∑ e : E × Fin m, |J e.1|) + ∑ v : V × Fin m, |h v.1|)
    · exact add_le_add (Finset.sum_le_sum fun _ _ => b ..) (Finset.sum_le_sum fun _ _ => a ..)
    simp [Fintype.sum_prod_type_right,B,mul_add]
  have bd : G.coverZ J h w ≤ ∑ _ : Spin (V × Fin m), exp (m * B) :=
    Finset.sum_le_sum fun s _ => exp_le_exp.mpr (c s)
  apply (sub_le_sub_right (log_le_log (G.coverZ_pos ..) bd) _).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,log_mul (by positivity)
    (exp_pos _).ne',log_exp]
  simp only [Spin,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,cap,B]
  exact le_of_eq (by ring)

def connectedRate (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB t : ℝ) (m : ℕ) :=
  log (indicatorMoment J h pB G m (t*log m)) / (m*log m)

theorem indicator_le (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB t : ℝ) (m : ℕ) :
    indicatorMoment J h pB G m (t*log m) ≤ exp (G.logMoment J h pB t m) := by
  rw [Graph.logMoment,exp_centered]
  refine mean_mono _ fun w _ => ?_
  split
  · exact le_rfl
  exact (exp_pos _).le

theorem range_bound (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) {t : ℝ} (ht : 0 ≤ t) (hm : 1 < m) :
    -(1:ℝ)/m ≤ connectedRate G J h pB t m ∧
    connectedRate G J h pB t m ≤ G.leading J h pB t m ∧
    G.leading J h pB t m ≤ t * cap G J h pB := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have dp := mul_pos hp (log_pos hm')
  have hq := mul_nonneg ht (log_pos hm').le
  have low := indicator_lower hc hr H (by omega : 0 < m) hq
  refine ⟨?_,?_,?_⟩
  · rw [connectedRate,le_div_iff₀ dp]
    have e := log_le_log (by positivity) low
    rw [log_div one_ne_zero hp.ne',log_one,zero_sub] at e
    rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',neg_one_mul]
    exact e
  · apply div_le_div_of_nonneg_right _ dp.le
    exact (log_le_iff_le_exp (lt_of_lt_of_le (by positivity) low)).mpr (indicator_le ..)
  rw [Graph.leading,div_le_iff₀ dp,← exp_le_exp,Graph.logMoment,exp_centered]
  apply mean_bound _ (exp_pos _).le
  intro w _
  rw [exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (log_bound w) hq).trans_eq (by ring)

end IsingGraphCovers.Orbits
