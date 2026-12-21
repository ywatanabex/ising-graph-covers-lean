module
public import IsingGraphCovers.Paper01.RateBoundary

/-! Part I B, leading order. The thresholds use limsups on the two original ensembles.
Every type in the envelope is a connected finite cover, and conversely. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open PhaseDiagram Ensemble

def profiles (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Set (ℕ × ℝ) :=
  {z | ∃ (m : ℕ) (w : Wiring E m), (G.lift w).support.Connected ∧
    z = (m, (log (G.coverZ J h w) - m*pB)/m)}

theorem profile_eq (T : RootedTree G) (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB) :
    range (fun i => ((table T hr H).d i,(table T hr H).Δ i)) = profiles G J h pB := by
  ext z
  constructor
  · rintro ⟨⟨m,C⟩,rfl⟩
    exact ⟨m,liftTuple T (rep C),(connected_tuple ..).mpr (rep_single C),rfl⟩
  rintro ⟨m,w,hw,rfl⟩
  obtain ⟨g,ag,_,_⟩ := T.tree_alignment w
  let u := T.alignedEquiv (⟨G.relabel w g,ag⟩ : T.Aligned m)
  have e : liftTuple T u = G.relabel w g := by simp [liftTuple,u]
  have hs : Single u := (connected_tuple T u).mp (e.symm ▸ (connected_relabel w g).mpr hw)
  let C := classOf u hs
  obtain ⟨a,ha⟩ := mem_orbit.mp ((orbit_eq (rep C) u).mp (rep_class C))
  refine ⟨⟨m,C⟩,?_⟩
  change (m,excessSum T J h pB m (rep C) / m) = _
  rw [excessSum,← ha,rename_lift,Graph.coverZ_relabel,e,Graph.coverZ_relabel]

def raw (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (t : ℝ) (n : ℕ) :=
  log ((G.allCovers J h n).moment (t*log n)) / (n * log n)

theorem uncenter {t v : ℝ} (H : Tendsto (G.leading J h pB t) atTop (𝓝 v)) :
    Tendsto (raw G J h t) atTop (𝓝 (t*pB+v)) := by
  apply (H.const_add (t*pB)).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_pos hn'
  simp only [Graph.leading,Graph.logMoment,centered,raw]
  field_simp
  ring

def LeadingLaw (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Prop :=
  let τ := tau G J h pB
  let σ := sigma G J h pB
  0 < τ ∧ τ ≤ σ ∧
    τ = min σ (sInf ((fun z : ℕ × ℝ => ((G.cycleRank:ℝ)-1 + 1/z.1)/z.2) ''
      profiles G J h pB)) ∧
    ∃ H : Strict G J h pB, ∀ (hr : 2 ≤ G.cycleRank) (T : RootedTree G),
      let A := table T hr H
      (∀ t ∈ Ico (0:ℝ) σ, ∃ v, A.Leads t v ∧ Tendsto (G.leading J h pB t) atTop (𝓝 v)) ∧
      (∀ t ∈ Ico (0:ℝ) σ, ∃ D : ℕ, ∃ κ > (0:ℝ),
        ∀ u ∈ Icc (0:ℝ) t, ∀ i, D < A.d i → A.line u i ≤ -κ) ∧
      (τ < σ →
        (∃ S : Finset (Kind (Chord T)), ∀ t ≥ (0:ℝ), ∃ v,
          A.Dominates t v S ∧ A.Leads t v ∧ Tendsto (G.leading J h pB t) atTop (𝓝 v) ∧
          Tendsto (raw G J h t) atTop (𝓝 (t*pB+v))) ∧
        ∃ i, A.Active τ i ∧ A.line τ i = 0 ∧ (∀ j, A.line τ j = 0 → A.Δ j ≤ A.Δ i) ∧
          ∀ S : Finset ℝ, (∀ t ∈ S, τ < t ∧ A.Crossing t) → S.card ≤ A.d i - 1)

theorem threshold_eq (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) (T : RootedTree G)
    (hb : (table T hr H).Boundary (sigma G J h pB)) :
    tau G J h pB = (table T hr H).critical (sigma G J h pB) := by
  have eq : {t | 0 ≤ t ∧ limsup (G.leading J h pB t) atTop = 0} =
      {t | 0 ≤ t ∧ Tendsto (G.leading J h pB t) atTop (𝓝 0)} := by
    ext t
    exact and_congr_right (fun ht => leading_limit hc hr H ht)
  rw [tau,eq]
  exact ((input T hc hr H).first hb).2.1.sSup_eq

theorem leading_law (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) {s t : ℝ} (hs : 0 < s) (hs0 : Flat (connectedRate G J h pB s))
    (ht : 0 ≤ t) (ht0 : ¬ Flat (connectedRate G J h pB t)) :
    LeadingLaw G J h pB := by
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  have b (R : RootedTree G) := (boundary R hc hr H hs hs0 ht ht0).1
  have e := threshold_eq hc hr H T (b T)
  refine ⟨(b T).pos.trans_eq e.symm,e.le.trans (min_le_left ..),?_,H,fun _ R => ?_⟩
  · rw [← profile_eq T hr H,← range_comp]
    exact e
  refine ⟨((input R hc hr H).first (b R)).2.2,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := exists_between hu.2
    exact (table R hr H).tail ((b R).2.1 v ⟨hu.1.trans_lt hv,hv'⟩) hu.1 hv
  have er := threshold_eq hc hr H R (b R)
  rw [er]
  intro gap
  obtain ⟨S,all⟩ := (input R hc hr H).diagram (b R) gap
  obtain ⟨i,ha,he,hmax⟩ := (b R).attained gap
  refine ⟨⟨S,fun u hu => ?_⟩,i,ha,he,hmax,Types.kink_bound (b R).pos ha⟩
  obtain ⟨v,dom,lead,conv⟩ := all u hu
  exact ⟨v,dom,lead,conv,uncenter conv⟩

end IsingGraphCovers.Orbits
