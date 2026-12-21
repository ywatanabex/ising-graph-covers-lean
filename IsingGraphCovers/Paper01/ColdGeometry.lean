module
public import IsingGraphCovers.Paper01.BondGeometry
public import IsingGraphCovers.Paper01.ColdReduction

/-! Low-temperature residual estimate from two deterministic inputs:
small-set expansion after pinning, and a pressure bound for the pinned spin sum. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Polymer

open Piece Hidden
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {m : ℕ} (G : Graph V E) (w : Wiring E m) (i : Idx (G.lift w))

private def port (x : Vert (G.lift w) i) (e : E) (f : Bool) : Vert (G.lift w) i :=
  let y := if f then (G.dst e,w e x.val.2) else (G.src e,(w e).symm x.val.2)
  if h : tag (G.lift w) y = i then ⟨y,h⟩ else x

private def hood (x : Vert (G.lift w) i) :=
  insert x (Finset.univ.image fun a : E × Bool => port G w i x a.1 a.2)

omit [Fintype V] [DecidableEq E] in
private theorem bound (x : Vert (G.lift w) i) :
    (hood G w i x).card ≤ Fintype.card E * 2 + 1 := by
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact Finset.card_image_le.trans (by simp)

omit [Fintype V] [DecidableEq E] in
private theorem neighbor (a : Edge (G.lift w) i) :
    let H := part (G.lift w) i
    H.dst a ∈ hood G w i (H.src a) ∧ H.src a ∈ hood G w i (H.dst a) := by
  constructor
  · apply Finset.mem_insert_of_mem
    refine mem_image.mpr ⟨(a.val.1,true),Finset.mem_univ _,?_⟩
    have hx := (dst (G.lift w) a.val).trans a.property
    change tag (G.lift w) (G.dst a.val.1,w a.val.1 a.val.2) = i at hx
    apply Subtype.ext
    simp [port,part,Graph.lift] at hx ⊢
    split
    · rfl
    contradiction
  apply Finset.mem_insert_of_mem
  refine mem_image.mpr ⟨(a.val.1,false),Finset.mem_univ _,?_⟩
  have hx := a.property
  change tag (G.lift w) (G.src a.val.1,a.val.2) = i at hx
  apply Subtype.ext
  simp [port,part,Graph.lift] at hx ⊢
  split
  · rfl
  contradiction

variable (h : ℝ) (P : (E → ℝ) → ℝ)

/-- Pinning a short-cycle cut requires at most two vertices per edge.
Neither an estimate on the unpinned pressure nor an FK law is assumed. -/
def Geometry : Prop :=
  ∃ γ > (0:ℝ), Strong fun J =>
    ∃ (C c : ℝ) (R₀ : ℕ), 0 ≤ C ∧ 0 < c ∧
      ∀ (m : ℕ) (w : Wiring E m) (i : Idx (G.lift w)), ∀ R ≥ R₀,
        ∀ S : Inputs E m, (∀ a ∈ S, mark (G.lift w) a = i) →
          Hits S (shortCycles G w i R) →
          let H := part (G.lift w) i
          let N : ℝ := Fintype.card (Vert (G.lift w) i)
          let j := fun d : Edge (G.lift w) i => J d.val.1
          ∃ D : Finset (Vert (G.lift w) i), D.card ≤ 2*S.card ∧
            (∀ B : Finset (Vert (G.lift w) i), (B.card:ℝ) ≤ exp (c*R) →
              2*γ*B.card ≤ ((Bond.edgeCut H B).card:ℝ) + (B ∩ D).card) ∧
            pinned H j h D ≤ exp (N*density G J h (P J) + C*N*exp (-c*R))

variable {G h P}

theorem Geometry.pinning (H : Geometry G h P) : PinningInput G h P := by
  obtain ⟨γ,hg,L₀,geo⟩ := H
  refine ⟨Fintype.card E*2+1,γ,hg,fun K L hl => ⟨max L₀ (L+1),fun J hJ => ?_⟩⟩
  obtain ⟨C,c,R₀,hC,hc,b⟩ := geo J (fun e => le_trans (le_max_left ..) (hJ e))
  refine ⟨C,c,R₀,hC,hc,fun m w i sz R hR S loc hit => ?_⟩
  obtain ⟨D,pins,expansion,pin⟩ := b m w i R hR S loc hit
  let j := fun a : Edge (G.lift w) i => J a.val.1
  have lb (a) : L+1 ≤ j a := le_trans (le_max_right ..) (hJ a.val.1)
  have hj (a) : 0 ≤ j a := by linarith [lb a]
  exact ⟨Bond.law _ j h D hj,pins,⟨Bond.data _ j h D (part_conn ..) (hood G w i)
    (neighbor G w i) (fun _ => mem_insert_self ..) (bound G w i) sz hl lb hj expansion⟩,
    Bond.pinned_eq ..,pin⟩

theorem Geometry.residual (H : Geometry G h (Bethe.pressure G h))
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ L : ℝ, ∀ J, (∀ e, L ≤ J e) →
      G.ResidualEstimate J (fun _ => h) (Bethe.pressure G h J) :=
  H.pinning.residual hc hr

end IsingGraphCovers.Cold
