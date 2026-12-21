module
public import IsingGraphCovers.Paper01.DiagramWarm
public import IsingGraphCovers.Paper01.SheetLDP

/-! An endpoint estimate on the no-section event puts the connected threshold
strictly beyond the critical tilt. The critical moment fixes the full threshold. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open Ensemble
omit [DecidableEq E] in
theorem connected_no_section (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {w : Wiring E m} (hm : 1 < m) (con : (G.lift w).support.Connected) : ¬ G.HasSheet w := by
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  obtain ⟨g,a,_,_⟩ := T.tree_alignment w
  rw [← Graph.hasSheet_relabel G w g]
  let u := T.alignedEquiv (⟨G.relabel w g,a⟩ : T.Aligned m)
  have e : liftTuple T u = G.relabel w g := by simp [u,liftTuple]
  have tr := (connected_tuple T u).mp (e.symm ▸ (connected_relabel w g).mpr con)
  rw [← e,Graph.no_sheet_iff T]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have fix := (mem_fixed ..).mp hi
  obtain ⟨j,hj⟩ := Fintype.exists_ne_of_one_lt_card (by simpa using hm : 1 < Fintype.card (Fin m)) i
  exact hj (tr.2 (· = i) (fun d k => by
    change u d k = i ↔ k = i
    exact ⟨fun h => (u d).injective (h.trans (fix d).symm),fun h => h.symm ▸ fix d⟩) i j rfl)

theorem gap (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (R : G.ResidualEstimate J h pB) (ha : 0 < G.excess J h pB)
    (D : LeadingLaw G J h pB) :
    G.cycleRank / G.excess J h pB < sigma G J h pB := by
  obtain ⟨ε,δ,C,he,hd,bd⟩ := R
  let s := G.cycleRank / G.excess J h pB + ε
  have hs : 0 < s := by unfold s; positivity
  have hp : 0 < sigma G J h pB := D.1.trans_le D.2.1
  obtain ⟨H,_⟩ := D.2.2.2
  have z : Flat (connectedRate G J h pB s) := by
    intro η he'
    have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [bd,eventually_gt_atTop 1,(L.const_mul_atTop he').eventually
      (eventually_ge_atTop |C|)] with n hn hm hg
    have hm' : 1 < (n:ℝ) := by exact_mod_cast hm
    have hp' : 0 < (n:ℝ) := by linarith
    have lg := log_pos hm'
    have low := indicator_lower hc hr H (by omega : 0 < n) (mul_pos hs lg).le
    have cmp : indicatorMoment J h pB G n (s*log n) ≤ G.residualMoment J h pB n (s*log n) := by
      refine mean_mono _ fun w _ => ?_
      by_cases con : (G.lift w).support.Connected
      · rw [ite_eq_left con,ite_eq_left (connected_no_section hc hr hm con)]
      rw [ite_eq_right con]
      split <;> positivity
    rw [connectedRate,div_le_iff₀ (mul_pos hp' lg)]
    refine (log_le_log ((one_div_pos.mpr hp').trans_le low) cmp).trans (hn.trans ?_)
    have pw : (n:ℝ)^(1-δ) ≤ n := by
      simpa using rpow_le_rpow_of_exponent_le hm'.le (show 1-δ ≤ 1 by linarith)
    change |C| ≤ η*log n at hg
    exact (mul_le_mul ((le_abs_self C).trans hg) pw (by positivity) (mul_pos he' lg).le).trans_eq
      (by ring)
  have bh : BddAbove {u | 0 ≤ u ∧ limsup (connectedRate G J h pB u) atTop = 0} := by
    by_contra bad
    exact hp.ne' (Real.sSup_of_not_bddAbove bad)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ he)
    (le_csSup bh (show s ∈ _ from ⟨hs.le,(connected_flat hc hr H hs.le).mpr z⟩))

theorem critical_zero (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (R : G.ResidualEstimate J h pB) (W : G.WiringLaw J h pB) :
    Tendsto (G.leading J h pB (G.cycleRank / G.excess J h pB)) atTop (𝓝 0) := by
  obtain ⟨z,_,_,L,_⟩ := (R.twoSpeeds hc hr W.pos W.support).2 (fun _ => 0) 0 tendsto_const_nhds
  apply (tendsto_add_atTop_iff_nat 1).mp
  have l := L.div_atTop (tendsto_log_atTop.comp size_atTop)
  simpa only [Graph.leading,Graph.logMoment,Function.comp_apply,div_div,
    add_zero,size] using l

end IsingGraphCovers.Orbits
