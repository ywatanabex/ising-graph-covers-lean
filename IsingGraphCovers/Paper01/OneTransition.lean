module
public import IsingGraphCovers.Paper01.ResidualGap

/-! When A and B both apply the leading pressure is the maximum of two lines. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open PhaseDiagram Ensemble

omit [DecidableEq E] in
theorem singleton_Z (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (w : Wiring E 1) :
    G.coverZ J h w = G.Z J h := by
  let S : Finset (Fin 1) := Finset.univ
  let e : Fin 0 ≃ {i // i ∉ S} := (Fintype.equivFinOfCardEq (by simp [S])).symm
  let v : Wiring E 0 := fun _ => 1
  have eq : w = extend e v := Subsingleton.elim ..
  rw [eq,split_Z,empty_Z]
  simp [S]

theorem one_line (T : RootedTree G) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) (t : ℝ) :
    let A := table T hr H
    A.line t A.one = t * G.excess J h pB - G.cycleRank := by
  dsimp only [PhaseDiagram.Types.line,PhaseDiagram.Types.fee,table,excessSum,Graph.excess]
  rw [singleton_Z]
  push_cast
  ring

theorem slope_le (T : RootedTree G) (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB)
    (W : G.WiringLaw J h pB) (i : Kind (Chord T)) : (table T hr H).Δ i ≤ G.excess J h pB := by
  obtain ⟨m,C⟩ := i
  cases m with
  | zero => exact ((rep_single C).1.false).elim
  | succ n =>
    have h := (W.support n (liftTuple T (rep C))).2
    rw [Graph.normalized,div_le_iff₀ W.pos,one_mul,sub_le_iff_le_add,
      div_le_iff₀ (size_pos n)] at h
    change (log _ - size n*pB)/size n ≤ _
    rw [div_le_iff₀ (size_pos n)]
    linarith

def TwoLines (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Prop :=
  let a := G.excess J h pB
  let r : ℝ := G.cycleRank
  tau G J h pB = r/a ∧ r/a < sigma G J h pB ∧
  ∀ t ≥ (0:ℝ), Tendsto (G.leading J h pB t) atTop (𝓝 (max 0 (t*a-r))) ∧
    Tendsto (raw G J h t) atTop (𝓝 (max (t*pB) (t*log (G.Z J h)-r)))

theorem two_lines (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (R : G.ResidualEstimate J h pB) (W : G.WiringLaw J h pB)
    (D : LeadingLaw G J h pB) : TwoLines G J h pB := by
  let a := G.excess J h pB
  let r : ℝ := G.cycleRank
  let θ := r/a
  have ha : 0 < a := W.pos
  have hθ : 0 ≤ θ := div_nonneg (Nat.cast_nonneg _) ha.le
  have eq : θ*a = r := div_mul_cancel₀ _ ha.ne'
  have hs : θ < sigma G J h pB := gap hc hr R ha D
  have zero := critical_zero hc hr R W
  have lo : θ ≤ tau G J h pB := by
    have bd : BddAbove {t | 0 ≤ t ∧ limsup (G.leading J h pB t) atTop = 0} := by
      by_contra bad
      exact D.1.ne' (Real.sSup_of_not_bddAbove bad)
    exact le_csSup bd (show θ ∈ _ from ⟨hθ,zero.limsup_eq⟩)
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  obtain ⟨_,_,form,H,data⟩ := D
  let A := table T hr H
  have identity : tau G J h pB = A.critical (sigma G J h pB) := by
    rw [← profile_eq T hr H,← range_comp] at form
    exact form
  have hi : tau G J h pB ≤ θ := by
    have bound : tau G J h pB ≤ A.ratio A.one :=
      identity.le.trans ((min_le_right ..).trans (csInf_le A.bounded ⟨A.one,rfl⟩))
    have line := (A.break_even A.one).mpr bound
    rw [show A.line _ A.one = _ from one_line T hr H _] at line
    exact (le_div_iff₀ ha).mpr (sub_nonpos.mp line)
  have center : tau G J h pB = θ := le_antisymm hi lo
  obtain ⟨v,lead,lim⟩ := (data hr T).1 θ ⟨hθ,hs⟩
  have vz : v = 0 := tendsto_nhds_unique lim zero
  obtain ⟨S,all⟩ := ((data hr T).2.2 (hi.trans_lt hs)).1
  refine ⟨center,hs,fun t ht => ?_⟩
  obtain ⟨u,_,peak,conv,_⟩ := all t ht
  have top (i) : A.line t i ≤ max 0 (t*a-r) := by
    have q : A.line θ i ≤ 0 := (lead.2.1 i).trans_eq vz
    unfold PhaseDiagram.Types.line at q ⊢
    rcases le_total t θ with h|h
    · exact le_trans (by linarith [mul_le_mul_of_nonneg_right h (A.gain i).le]) (le_max_left ..)
    have b : A.Δ i ≤ a := slope_le T hr H W i
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h)]) (le_max_right ..)
  have value : u = max 0 (t*a-r) := by
    apply le_antisymm
    · rcases peak.2.2 with e|⟨i,e⟩
      · exact e.le.trans (le_max_left ..)
      exact e.ge.trans (top i)
    exact max_le peak.1 ((one_line T hr H t).ge.trans (peak.2.1 A.one))
  subst u
  refine ⟨conv,?_⟩
  have full := uncenter conv
  rw [add_max,add_zero,show t*pB+(t*a-r) = t*log (G.Z J h)-r by unfold a Graph.excess; ring] at full
  exact full

/-- The regimes of A and B intersect on every balanced, propagating base at
sufficiently small uniform coupling. Both thresholds use the manuscript's limsups. -/
theorem balanced_high_temperature {g : ℕ} (bal : Circuit.TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ u ∈ Ioc (0:ℝ) j,
      let J : E → ℝ := fun _ => u
      let p := Bethe.pressure G 0 J
      LeadingLaw G J 0 p ∧ TwoLines G J 0 p ∧ G.UniformResidual J 0 p ∧
        G.WiringLaw J 0 p ∧ G.TwoSpeeds J 0 p := by
  obtain ⟨x,hx,d⟩ := high_temperature hc hr
  obtain ⟨y,hy,a⟩ := Bethe.high_temperature_with_gain G bal.lift
  refine ⟨min x y,lt_min hx hy,fun u hu => ?_⟩
  obtain ⟨ux,uy⟩ := le_min_iff.mp hu.2
  have L := d (fun _ => u) (fun _ => ⟨hu.1,ux⟩)
  obtain ⟨cut,nn⟩ := a u ⟨hu.1,uy⟩
  have W := cut.wiringLaw hc hr nn
  exact ⟨L,two_lines hc hr cut.residual W L,cut.two_sided hc hr nn,W,
    cut.residual.twoSpeeds hc hr W.pos W.support⟩

end IsingGraphCovers.Orbits
