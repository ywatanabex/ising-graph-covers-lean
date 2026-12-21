module
public import IsingGraphCovers.Paper01.PieceSize
public import IsingGraphCovers.Paper01.Propagation

/-! Additive certificates on disjoint components. In a bounded component the
complement of a spanning tree can be hidden simultaneously. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Piece
open Real Filter Set
open scoped Topology Classical

open Finset Hidden Faces
variable {V E : Type} {m R : ℕ} {G : Graph V E} {w : Wiring E m}
    {c : Idx (G.lift w)}

private theorem depth_lt {U D : Type} [Fintype U] {H : Graph U D}
    (T : RootedTree H) (x : U) : T.depth x < Fintype.card U := by
  have seen (n : ℕ) (u : U) (hu : T.depth u = n) :
      ∀ i ≤ n, ∃ v, T.depth v = i := by
    induction n generalizing u with
    | zero => intro i hi; exact ⟨u,by omega⟩
    | succ k ih =>
      intro i hi
      by_cases e : i = k+1
      · exact ⟨u,hu.trans e.symm⟩
      have hn : u ≠ T.root := fun he => by have := (T.depth_eq_zero u).mpr he;omega
      exact ih (T.parent u) (by have := T.depth_parent hn;omega) _ (by omega)
  have sub : range (T.depth x+1) ⊆ univ.image T.depth := by
    intro i hi
    obtain ⟨v,hv⟩ := seen _ x rfl i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact mem_image.mpr ⟨v,mem_univ _,hv⟩
  simpa using (Finset.card_le_card sub).trans card_image_le

def Local (G : Graph V E) (w : Wiring E m) (c : Idx (G.lift w)) (R : ℕ)
    (S : Inputs E m) :=
  (∀ a ∈ S, mark (G.lift w) a = c) ∧ Short G w R S

private theorem tree_route (T : RootedTree (part (G.lift w) c))
    {S : Inputs E m} (hs : ∀ e, T.IsTreeEdge e → e.val ∉ S)
    (x : Vert (G.lift w) c) :
    Route G w S (T.depth x) x.val T.root.val := by
  suffices ∀ k, ∀ u, T.depth u = k → Route G w S k u.val T.root.val from this _ x rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    rw [(T.depth_eq_zero u).mp hu]
    exact .stay
  | succ k ih =>
    intro u hu
    have hn : u ≠ T.root := fun he => by have := (T.depth_eq_zero u).mpr he; omega
    have he := hs (T.edge u) ⟨u,hn,rfl⟩
    rcases T.parent_edge u hn with ⟨a,b⟩|⟨a,b⟩
    · have t := ih _ (Nat.succ.inj (b.trans hu))
      rw [← a]
      exact .bwd he t
    · have t := ih _ (Nat.succ.inj (b.trans hu))
      rw [← a]
      exact .fwd he t

variable [Fintype V] [Fintype E]

theorem small_set (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hn : ¬ G.HasSheet w) (c : Idx (G.lift w))
    (hR : 2 * Fintype.card (Vert (G.lift w) c) ≤ R) :
    ∃ S, Local G w c R S ∧ 2*G.cycleRank-1 ≤ S.card := by
  let H := G.lift w
  have rankbd := (rank G w c hc hr hn).2
  have hv := Fintype.card_pos (α := Vert H c)
  have : Nonempty (Edge H c) := Fintype.card_pos_iff.mp (by
    change _ ≤ Fintype.card (Edge H c) at rankbd
    omega)
  let T := TreeGauge.bfsTree (part H c) (part_conn H c) (Classical.arbitrary _)
  let U := univ.filter fun a : Edge H c => ¬ T.IsTreeEdge a
  let S := U.image (fun a => a.val)
  have hs : ∀ e, T.IsTreeEdge e → e.val ∉ S := by
    intro e he h
    obtain ⟨a,ha,e'⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2 ((Subtype.ext e' : a = e).symm ▸ he)
  refine ⟨S,⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.property
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    have u := tree_route T hs ((part H c).src b)
    have v := tree_route T hs ((part H c).dst b)
    exact (u.join v.rev).mono (by
      have h1 := depth_lt T ((part H c).src b)
      have h2 := depth_lt T ((part H c).dst b)
      exact le_trans (by rw [two_mul];exact Nat.add_le_add h1.le h2.le) hR)
  · unfold S U
    rw [Finset.card_image_of_injective _ Subtype.val_injective,← Fintype.card_subtype,
      Fintype.card_subtype_compl]
    have he := T.card_treeEdges
    rw [Nat.card_eq_fintype_card] at he
    change _ ≤ Fintype.card (Edge H c) at rankbd
    change Fintype.card (Vert H c) + _ ≤ _ at rankbd
    change 2*G.cycleRank-1 ≤ Fintype.card (Edge H c) -
      Fintype.card {e // T.IsTreeEdge e}
    rw [he]
    omega



omit [Fintype V] [Fintype E] in
private theorem keep {A S : Inputs E m} {x y : V × Fin m} (p : Route G w S R x y)
    (hx : tag (G.lift w) x = c)
    (h : ∀ a ∈ A, mark (G.lift w) a = c → a ∈ S) : Route G w A R x y := by
  induction p with
  | stay => exact .stay
  | @fwd _ _ e i hi _ ih =>
    have he : mark (G.lift w) (e,i) = c := hx
    exact .fwd (fun ha => hi (h _ ha he)) (ih ((dst (G.lift w) (e,i)).trans he))
  | @bwd _ _ e i hi _ ih =>
    have he := (dst (G.lift w) (e,i)).symm.trans hx
    exact .bwd (fun ha => hi (h _ ha he)) (ih he)

theorem combine (S : Idx (G.lift w) → Inputs E m)
    (h : ∀ c, Local G w c R (S c)) :
    ∑ c, (S c).card ≤ capacity G w R := by
  have dis : (↑(Finset.univ : Finset (Idx (G.lift w))) : Set _).PairwiseDisjoint S := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun e he he' =>
      hab (((h _).1 _ he).symm.trans ((h _).1 _ he'))
  rw [← Finset.card_biUnion dis]
  apply Short.le
  intro a ha
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
  apply keep ((h b).2 a hb) ((h b).1 a hb)
  intro e he eq
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp he
  exact (((h d).1 _ hd).symm.trans eq) ▸ hd

end IsingGraphCovers.Piece
