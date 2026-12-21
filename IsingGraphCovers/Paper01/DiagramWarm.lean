module
public import IsingGraphCovers.Paper01.ExtensiveGain
public import IsingGraphCovers.Paper01.LeadingCriterion

/-! Part I B at zero field. No balance, propagation or residual hypothesis.
All positive couplings may vary independently in a fixed high-temperature interval. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open Hidden Bethe Circuit Finset

theorem leading_of_estimates (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) (localBound : LocalBound G J h pB)
    {c : ℝ} (hp : 0 < c)
    (large : ∀ m : ℕ, 1 ≤ m → ∃ w : Wiring E m, (G.lift w).support.Connected ∧
      m*c ≤ G.gain J h pB w) :
    LeadingLaw G J h pB := by
  obtain ⟨s,hs,a⟩ := small_power hc hr H localBound
  obtain ⟨t,ht,b⟩ := extensive hp large
  exact leading_law hc hr H hs a ht b

theorem warm_local (G : Graph V E) {x : ℝ} (hx : 0 ≤ x) (small : alphabet E * x ≤ 1/2)
    (lo : ∀ e, 0 < tanh (J e)) (up : ∀ e, tanh (J e) ≤ x) :
    LocalBound G J 0 (zeroFieldTree G J) := by
  let z := alphabet E*x
  have hz : 0 ≤ z := mul_nonneg (zero_le_one.trans (alphabet_ge E)) hx
  have hz' : z < 1 := small.trans_lt (by norm_num)
  refine ⟨2*z,by positivity,fun ε he => ?_⟩
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one hz hz').const_mul
    ((Fintype.card E:ℝ)*2*z)
  rw [mul_zero] at l
  obtain ⟨R,hR⟩ := (l.eventually_lt_const he).exists
  refine ⟨R,fun m w _ => ?_⟩
  have no : shortest (G.lift w) 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    have c := (mem_filter.mp (mem_filter.mp hC).1).2.1
    exact (card_pos.mpr c).ne' (mem_filter.mp hC).2
  have g := (weight_upper (G := G) lo up w).trans (gas_tail (R := R) (g := 0) hx small
    (fun _ _ => Nat.zero_le _))
  rw [exp_le_exp,no,Finset.card_empty,Nat.cast_zero,zero_mul,zero_add,pow_one,pow_succ] at g
  unfold z at *
  linarith [mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) m)]

theorem leading_warm (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {x : ℝ} (hx : 0 ≤ x) (small : alphabet E * x ≤ 1/2)
    (lo : ∀ e, 0 < tanh (J e)) (up : ∀ e, tanh (J e) ≤ x)
    (sum : ∑ e, tanh (J e) ≤ 1/9) :
    LeadingLaw G J 0 (Bethe.pressure G 0 J) := by
  rw [edges_eq G (fun e => (lo e).le) sum]
  obtain ⟨c,hc',large⟩ := cycle_lift hc hr lo
  exact leading_of_estimates hc hr (strict_warm hc hr lo) (warm_local G hx small lo up) hc' large

theorem high_temperature (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J : E → ℝ, (∀ e, J e ∈ Ioc (0:ℝ) j) →
      LeadingLaw G J 0 (Bethe.pressure G 0 J) := by
  let D := alphabet E + Fintype.card E
  have dp : 0 < D := add_pos_of_pos_of_nonneg
    (lt_of_lt_of_le zero_lt_one (alphabet_ge E)) (Nat.cast_nonneg _)
  let x := (1/9)/D
  have xp : 0 < x := by unfold x; positivity
  have a : D*x = 1/9 := mul_div_cancel₀ _ dp.ne'
  have hx : alphabet E * x ≤ 1/2 := by
    unfold D at a
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card E)) xp.le]
  have cont : ContinuousAt tanh (0:ℝ) := by
    simp_rw [show tanh = fun t : ℝ => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.continuousAt.div continuous_cosh.continuousAt (cosh_pos _).ne'
  obtain ⟨j,hj,h⟩ := Metric.mem_nhds_iff.mp
    (cont.eventually (gt_mem_nhds (show tanh 0 < x by simpa using xp)))
  refine ⟨j/2,half_pos hj,fun J hJ => ?_⟩
  have up (e) : tanh (J e) ≤ x := (h (show J e ∈ Metric.ball (0:ℝ) j by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (hJ e).1]
    exact (hJ e).2.trans_lt (half_lt_self hj))).le
  refine leading_warm hc hr xp.le hx ?_ up ?_
  · intro e
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith [(hJ e).1])))
      (by norm_num)) (cosh_pos _)
  apply le_trans (sum_le_sum (s := Finset.univ) fun e _ => up e)
  rw [sum_const,Finset.card_univ,nsmul_eq_mul,← a]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans (alphabet_ge E))) xp.le

end IsingGraphCovers.Orbits
