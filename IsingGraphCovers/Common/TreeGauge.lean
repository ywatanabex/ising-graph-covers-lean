module

public import IsingGraphCovers.Common.Faces

/-! Rooted spanning trees for the alignment in Part I, §2.1,
and the face coordinates in Part II.

`Faces.RootedTree G` encodes a rooted spanning tree by a depth function and a
parent edge at every non-root vertex. Here we build one from connectivity of
the base (`G.support.Connected`, the package's convention: connectivity of the
underlying simple graph):

* `depth hconn r v`: the least length of a walk from `v` to `r` in the
  support (graph distance, defined with `Nat.find`); `depth_eq_zero_iff`.
* `exists_parent`: for `v ≠ r`, some edge joins `v` to a vertex `u` with
  `depth u + 1 = depth v` (the first edge of a shortest walk from `v` to `r`).
* `bfsTree hconn r`: the rooted tree with root `r`, depth `depth hconn r`, and
  parent edge chosen as above (the edge chosen at the root is an arbitrary edge
  and is not used). It needs `Nonempty E`; `nonempty_edge` derives it from
  connectivity when `V` has two vertices.
* Unconditional consequences for connected bases: `connected_tree_alignment`
  (every wiring can be relabelled to the identity on a spanning tree without
  changing `coverZ` or the defects of closed walks), `connected_alignEquiv` and
  `connected_card_wiring`/`connected_card_aligned` (wirings ≅ aligned wirings ×
  normalized relabellings; the aligned wirings number
  `(M!)^{|E| - (|V| - 1)}`), and `card_vertices_le` (`|V| - 1 ≤ |E|`). -/

@[expose] public noncomputable section
namespace IsingGraphCovers.TreeGauge
open Faces Wiring SimpleGraph

variable {V E : Type} {M : ℕ} (G : Graph V E)

open Classical in
/-- Graph distance to `r` in the support, as the least length of a walk
(defined directly with `Nat.find`; for a connected support it equals
`SimpleGraph.dist v r`). -/
def depth (hconn : G.support.Connected) (r v : V) : ℕ :=
  Nat.find (p := fun n => ∃ p : G.support.Walk v r, p.length = n)
    (let ⟨p⟩ := hconn.preconnected v r; ⟨p.length, p, rfl⟩)

open Classical in
theorem depth_le (hconn : G.support.Connected) (r : V) {v : V} (p : G.support.Walk v r) :
    depth G hconn r v ≤ p.length :=
  Nat.find_min' _ ⟨p, rfl⟩

open Classical in
theorem exists_walk_depth (hconn : G.support.Connected) (r v : V) :
    ∃ p : G.support.Walk v r, p.length = depth G hconn r v :=
  Nat.find_spec (p := fun n => ∃ p : G.support.Walk v r, p.length = n) _

theorem depth_eq_zero_iff (hconn : G.support.Connected) (r v : V) :
    depth G hconn r v = 0 ↔ v = r := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_depth G hconn r v
    exact Walk.eq_of_length_eq_zero (hp.trans h)
  · rintro rfl
    have := depth_le G hconn v (Walk.nil : G.support.Walk v v)
    simpa using this

/-- The last edge of a shortest walk: for `v ≠ r` there is an edge `e` joining
`v` to a vertex one step closer to `r`. -/
theorem exists_parent (hconn : G.support.Connected) (r : V) {v : V} (hv : v ≠ r) :
    ∃ e : E,
      (G.dst e = v ∧ depth G hconn r (G.src e) + 1 = depth G hconn r v) ∨
      (G.src e = v ∧ depth G hconn r (G.dst e) + 1 = depth G hconn r v) := by
  obtain ⟨p, hp⟩ := exists_walk_depth G hconn r v
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ u _ hadj q =>
    have h1 : depth G hconn r u ≤ q.length := depth_le G hconn r q
    have h2 : depth G hconn r v ≤ depth G hconn r u + 1 := by
      obtain ⟨q', hq'⟩ := exists_walk_depth G hconn r u
      have := depth_le G hconn r (Walk.cons hadj q')
      simp only [Walk.length_cons] at this
      omega
    simp only [Walk.length_cons] at hp
    have hd : depth G hconn r u + 1 = depth G hconn r v := by omega
    obtain ⟨e, he | he⟩ := hadj
    · exact ⟨e, Or.inr ⟨he.1, he.2 ▸ hd⟩⟩
    · exact ⟨e, Or.inl ⟨he.2, he.1 ▸ hd⟩⟩

/-- A connected base with two distinct vertices has an edge. -/
theorem nonempty_edge (hconn : G.support.Connected) {u v : V} (huv : u ≠ v) : Nonempty E := by
  obtain ⟨e, -⟩ := exists_parent G hconn u huv.symm
  exact ⟨e⟩

open Classical in
/-- The breadth-first rooted spanning tree: depth = distance to `r`, parent edge
the last edge of a shortest walk. -/
def bfsTree [Nonempty E] (hconn : G.support.Connected) (r : V) : RootedTree G where
  root := r
  depth v := depth G hconn r v
  edge v := if hv : v = r then Classical.arbitrary E else (exists_parent G hconn r hv).choose
  depth_eq_zero v := depth_eq_zero_iff G hconn r v
  parent_edge v hv := by
    simp only [hv, ↓reduceDIte]
    exact (exists_parent G hconn r hv).choose_spec

@[simp] theorem bfsTree_root [Nonempty E] (hconn : G.support.Connected) (r : V) :
    (bfsTree G hconn r).root = r := rfl

/-- **A connected base has a rooted spanning tree** (with any prescribed root). -/
theorem exists_rootedTree [Nonempty E] (hconn : G.support.Connected) (r : V) :
    ∃ T : RootedTree G, T.root = r := ⟨bfsTree G hconn r, rfl⟩

variable [DecidableEq V]

/-- `Faces.RootedTree.tree_alignment` for every connected base. -/
theorem connected_tree_alignment [Fintype V] [Fintype E] [Nonempty E]
    (hconn : G.support.Connected) (w : Wiring E M) :
    ∃ g : V → Equiv.Perm (Fin M),
      (∀ e, (bfsTree G hconn (G.src (Classical.arbitrary E))).IsTreeEdge e →
        G.relabel w g e = 1) ∧
      (∀ (J : E → ℝ) (h : V → ℝ), G.coverZ J h (G.relabel w g) = G.coverZ J h w) ∧
      (∀ rels : List (Word E), (∀ u ∈ rels, IsClosed G u) →
        defects (G.relabel w g) rels = defects w rels) :=
  (bfsTree G hconn _).tree_alignment w

/-- For a connected base, wirings are in bijection with pairs (aligned wiring,
normalized relabelling) for the breadth-first tree at any root. -/
def connected_alignEquiv [Finite V] [Nonempty E] (hconn : G.support.Connected) (r : V) :
    Wiring E M ≃ (bfsTree G hconn r).Aligned M × (bfsTree G hconn r).Potential M :=
  (bfsTree G hconn r).alignEquiv

/-- Counting form for a connected base:
`|Wiring| = |aligned wirings| · (M!)^{|V| - 1}` and the aligned wirings number
`(M!)^{|E| - (|V| - 1)}`. -/
theorem connected_card_wiring [Fintype V] [Fintype E] [Nonempty E]
    (hconn : G.support.Connected) (r : V) :
    Nat.card (Wiring E M) =
        Nat.card ((bfsTree G hconn r).Aligned M) * M.factorial ^ (Fintype.card V - 1) ∧
      Nat.card ((bfsTree G hconn r).Aligned M) =
        M.factorial ^ (Fintype.card E - (Fintype.card V - 1)) :=
  ⟨(bfsTree G hconn r).card_wiring, (bfsTree G hconn r).card_aligned⟩

omit [DecidableEq V] in
/-- A connected base has at least `|V| - 1` edges. -/
theorem card_vertices_le [Fintype V] [Fintype E] [Nonempty E] (hconn : G.support.Connected)
    (r : V) : Fintype.card V - 1 ≤ Fintype.card E := by
  classical
  rw [← (bfsTree G hconn r).card_treeEdges, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

/-- With the counts combined: `|Wiring| = (M!)^{|E|}` splits as
`(M!)^{|E| - (|V|-1)} · (M!)^{|V|-1}` for every connected base. -/
theorem connected_card_split [Fintype V] [Fintype E] [Nonempty E]
    (hconn : G.support.Connected) (r : V) :
    Nat.card (Wiring E M) =
      M.factorial ^ (Fintype.card E - (Fintype.card V - 1)) * M.factorial ^ (Fintype.card V - 1) := by
  obtain ⟨h1, h2⟩ := connected_card_wiring (M := M) G hconn r
  rw [h1, h2]

end IsingGraphCovers.TreeGauge
