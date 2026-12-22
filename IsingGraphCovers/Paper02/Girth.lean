module
public import IsingGraphCovers.Paper02.TreeExtension

/-! Compute the girth from the finite edge set. In a connected graph
of rank at least two the minimum is attained. Below it every nonempty
set of edges has a leaf, as required for projection from a lift. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Finset Orbits Faces CycleLift
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    {G : Graph V E}

def girth (G : Graph V E) : ℕ := sInf (Finset.card '' (circuits G : Set (Finset E)))

omit [Fintype V] [DecidableEq E] in
theorem girth_le {C : Finset E} (h : IsCircuit G C) : girth G ≤ C.card :=
  Nat.sInf_le ⟨C,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

omit [Fintype V] in
private theorem subcircuit {A : Finset E} (ne : A.Nonempty) (ev : IsEven G A) :
    ∃ C ∈ circuits G, C ⊆ A := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨P,hP,hu,_⟩ := decompose G A ev
  rw [← hu] at ha
  obtain ⟨C,c,_⟩ := mem_biUnion.mp ha
  exact ⟨C,hP c,fun b h => by rw [← hu]; exact mem_biUnion.mpr ⟨C,c,h⟩⟩

theorem has_shortest (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    (shortest G (girth G)).Nonempty := by
  obtain ⟨A,_,ne,ev⟩ := even_exists G hc.nonempty univ (by rw [card_univ]; exact (ample hc hr).le)
  obtain ⟨C,c,_⟩ := subcircuit ne ev
  obtain ⟨D,d,hd⟩ := exists_min_image (circuits G) Finset.card ⟨C,c⟩
  refine ⟨D,mem_filter.mpr ⟨d,le_antisymm ?_ (girth_le (mem_filter.mp d).2)⟩⟩
  apply le_csInf
  · exact ⟨_,D,d,rfl⟩
  rintro _ ⟨B,b,rfl⟩
  exact hd B b

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem tree_leaf (U : RootedTree G) {A : Finset E} (ne : A.Nonempty)
    (sub : ∀ a ∈ A, U.IsTreeEdge a) :
    ∃ a ∈ A, Leaf G A a (G.src a) ∨ Leaf G A a (G.dst a) := by
  let B := univ.filter fun v => v ≠ U.root ∧ U.edge v ∈ A
  have b : B.Nonempty := by
    obtain ⟨a,ha⟩ := ne
    obtain ⟨v,hv,rfl⟩ := sub a ha
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv,ha⟩⟩
  obtain ⟨v,hv,top⟩ := exists_max_image B U.depth b
  obtain ⟨nv,va⟩ := (mem_filter.mp hv).2
  have leaf : Leaf G A (U.edge v) v := by
    intro e he eq
    obtain ⟨u,nu,rfl⟩ := sub e he
    have depth := top u (mem_filter.mpr ⟨mem_univ _,nu,he⟩)
    have h := U.parent_edge u nu
    have : u = v := by grind
    rw [this]
  refine ⟨_,va,?_⟩
  rcases U.parent_edge v nv with ⟨h,_⟩|⟨h,_⟩
  · exact Or.inr (by rw [h]; exact leaf)
  exact Or.inl (by rw [h]; exact leaf)

theorem below_girth (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ForestBelow G (girth G) := by
  intro A ne lt
  have ind : IndependentEdges G A := by
    intro B sub b ev
    obtain ⟨C,hC,c⟩ := subcircuit b ev
    exact lt.not_ge ((girth_le (mem_filter.mp hC).2).trans (card_le_card (c.trans sub)))
  obtain ⟨U,hU⟩ := extend_to_tree hc hr ind
  exact tree_leaf U ne hU

end IsingGraphCovers.Circuit
