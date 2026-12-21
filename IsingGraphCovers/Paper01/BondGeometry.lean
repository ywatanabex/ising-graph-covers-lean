module
public import IsingGraphCovers.Paper01.BondMeasure

/-! The component geometry needed by the pinning bound. A small touched
cluster has a boundary edge whenever the ambient graph is connected. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold.Bond
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : ℝ)

open Piece
variable (D : Finset V)

omit [DecidableEq E] in
theorem joined (N : V → Finset V)
    (adj : ∀ e, G.dst e ∈ N (G.src e) ∧ G.src e ∈ N (G.dst e))
    {C : Finset V} (hc : C ∈ atoms G D) : Polymer.Joined N C := by
  obtain ⟨A,_,ha⟩ := mem_biUnion.mp hc
  obtain ⟨c,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv⟩ := onto G A c
  refine ⟨⟨v,mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩,?_⟩
  rintro S sub ⟨x,hx⟩ ne
  by_contra! h
  have edge (a : A) : (G.src a.val ∈ S) = (G.dst a.val ∈ S) := by
    have eq : tag (opened G A) (G.dst a.val) = tag (opened G A) (G.src a.val) :=
      dst (opened G A) a
    apply propext
    constructor
    · intro hs
      by_contra hn
      exact h _ hs _ (mem_filter.mpr ⟨Finset.mem_univ _,eq.trans (mem_filter.mp (sub hs)).2⟩)
        hn (adj a.val).1
    intro hs
    by_contra hn
    exact h _ hs _ (mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans (mem_filter.mp (sub hs)).2⟩)
      hn (adj a.val).2
  apply ne
  apply Finset.Subset.antisymm sub
  intro y hy
  have same := (mem_filter.mp (sub hx)).2.trans (mem_filter.mp hy).2.symm
  exact Eq.mp (along (opened G A) (fun v => v ∈ S) edge
    (SimpleGraph.ConnectedComponent.exact same)) hx

omit [DecidableEq E] in
theorem has_cut (con : G.support.Connected)
    {C : Finset V} (hn : C.Nonempty) (small : C.card < Fintype.card V) :
    1 ≤ (edgeCut G C).card := by
  by_contra! bad
  have eq (e : E) : (G.src e ∈ C) = (G.dst e ∈ C) := by
    apply propext
    by_contra h
    exact (show 0 < (edgeCut G C).card from card_pos.mpr
      ⟨e,mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩).not_ge (by omega)
  obtain ⟨x,hx⟩ := hn
  have all : C = Finset.univ := Finset.eq_univ_of_forall fun y =>
    Eq.mp (along G (fun v => v ∈ C) eq (con x y)) hx
  simp [all] at small

/-- Once a geometric expansion inequality has been supplied, there is no
probabilistic assumption on large clusters. -/
def data (con : G.support.Connected) (N : V → Finset V)
    (adj : ∀ e, G.dst e ∈ N (G.src e) ∧ G.src e ∈ N (G.dst e))
    (self : ∀ v, v ∈ N v) {d K R : ℕ} (deg : ∀ v, (N v).card ≤ d)
    (size : K ≤ Fintype.card V) {γ c L : ℝ} (hl : 0 ≤ L)
    (b : ∀ e, L+1 ≤ J e) (hj : ∀ e, 0 ≤ J e)
    (grow : ∀ C : Finset V, (C.card:ℝ) ≤ exp (c*R) →
      2*γ*C.card ≤ ((edgeCut G C).card:ℝ) + (C ∩ D).card) :
    (law G J h D hj).Data d K R γ c L where
  N := N
  self := self
  degree := deg
  joined _ hc := joined G D _ adj hc
  cut C := (edgeCut G C).card
  closed C _ := boundary_prob G J h D hj hl b C
  small _ hc le := has_cut G con (joined G D _ adj hc).1 (le.trans_le size)
  expand C _ le := grow C le

end IsingGraphCovers.Cold.Bond
