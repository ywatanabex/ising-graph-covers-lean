module

public import IsingGraphCovers.Common.Returns
public import IsingGraphCovers.Common.Ising
public import Mathlib.Tactic

/-! Invariance of face
words under reversal, rotation and sheet relabelling, and the alignment of a
wiring along a rooted spanning tree.

* `follow_rev`, `fixed_rev`, `moved_rev`: reading a word backwards (`rev`)
  inverts its permutation, so the number of closed lifts `b_f` and of open lifts
  do not depend on the orientation of a face. `defects_map` shows that the
  defect count is unchanged when each relator is replaced by its reversal or a
  cyclic rotation (`defects_orient`).
* `IsWalk`, `follow_relabel`: along a walk from `x` to `y` in the base,
  relabelling the sheets by `g` (`Graph.relabel`) conjugates the transport:
  `g y * follow w u * (g x)⁻¹`. Hence for closed walks `fixed`, `moved` and
  `defects` are invariant (`fixed_relabel`, `defects_relabel`), as is the
  partition function (`Graph.coverZ_relabel`).
* `RootedTree`, `exists_tree_gauge`: for a rooted spanning tree, encoded by a
  depth function and a parent edge at every non-root vertex, every wiring can be
  relabelled so that all tree edges carry the identity, without changing
  `coverZ` or the defects of any family of closed face walks
  (`tree_alignment`). This gives the alignment used in Part I, §2.1,
  and in the face coordinates of Part II.
* `alignEquiv`, `card_wiring`, `card_aligned`: wirings are in bijection with
  pairs (aligned wiring, sheet relabelling normalized at the root); a spanning
  tree has `|V| - 1` edges (`card_treeEdges`), so the aligned wirings are free
  permutations on the `|E| - |V| + 1` non-tree edges, and the uniform law on
  wirings pushes forward to the uniform law on `Sym_M^r`. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Faces
open Finset Wiring

variable {V E : Type} {M : ℕ}

/-! ### Reversal and rotation -/

/-- The word read backwards: reverse the order and flip every orientation. -/
def rev (u : Word E) : Word E := (u.map fun a => (a.1, !a.2)).reverse

theorem rev_cons (a : E × Bool) (u : Word E) : rev (a :: u) = rev u ++ [(a.1, !a.2)] := by
  simp [rev]

@[simp] theorem rev_rev (u : Word E) : rev (rev u) = u := by
  simp [rev, List.map_reverse, Function.comp_def]

theorem follow_rev (w : Wiring E M) (u : Word E) : follow w (rev u) = (follow w u)⁻¹ := by
  induction u with
  | nil => simp [rev, follow]
  | cons a l ih =>
    rw [rev_cons, follow_append, ih]
    obtain ⟨e, b⟩ := a
    cases b <;> simp [follow, mul_inv_rev]

/-- Fixed points of a permutation, its inverse, and a conjugate agree. -/
theorem card_fixed_inv (P : Equiv.Perm (Fin M)) :
    #{i | P⁻¹ i = i} = #{i | P i = i} := by
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; conv_lhs => rw [← h]
    simp
  · intro h; conv_lhs => rw [← h]
    simp

theorem card_fixed_conj (P g : Equiv.Perm (Fin M)) :
    #{i | (g * P * g⁻¹) i = i} = #{i | P i = i} := by
  apply card_bij' (fun i _ => g⁻¹ i) (fun i _ => g i)
  · intro i hi
    rw [mem_filter_univ] at hi ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hi
    conv_rhs => rw [← hi]
    simp
  · intro i hi
    rw [mem_filter_univ] at hi ⊢
    simp [hi]
  · intro i _; simp
  · intro i _; simp

theorem fixed_rev (w : Wiring E M) (u : Word E) : fixed w (rev u) = fixed w u := by
  unfold fixed
  rw [follow_rev]
  exact card_fixed_inv _

theorem moved_eq (w : Wiring E M) (u : Word E) : moved w u = M - fixed w u := by
  have := fixed_add_moved w u; omega

theorem moved_rev (w : Wiring E M) (u : Word E) : moved w (rev u) = moved w u := by
  rw [moved_eq, moved_eq, fixed_rev]

theorem moved_rotate (w : Wiring E M) (u v : Word E) :
    moved w (u ++ v) = moved w (v ++ u) := by
  rw [moved_eq, moved_eq, fixed_rotate]

/-- Replacing each relator by a word with the same number of moved sheets
does not change the defect count. -/
theorem defects_map (w : Wiring E M) (f : Word E → Word E) (rels : List (Word E))
    (hf : ∀ u ∈ rels, moved w (f u) = moved w u) :
    defects w (rels.map f) = defects w rels := by
  unfold defects
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun u hu => hf u hu

/-- **Orientation of faces does not matter.** Reversing any subfamily of the
relators leaves `defects` unchanged. -/
theorem defects_orient (w : Wiring E M) (c : Word E → Bool) (rels : List (Word E)) :
    defects w (rels.map fun u => if c u then rev u else u) = defects w rels :=
  defects_map w _ rels fun u _ => by split_ifs <;> simp [moved_rev]

/-- The defect count is the number of relators times `M` minus the closed lifts. -/
theorem defects_add_fixed (w : Wiring E M) (rels : List (Word E)) :
    defects w rels + (rels.map (fixed w)).sum = rels.length * M := by
  induction rels with
  | nil => simp [defects]
  | cons u l ih =>
    simp only [defects, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := fixed_add_moved w u
    rw [Nat.succ_mul]
    omega

/-! ### Walks and sheet relabelling -/

/-- `u` is a walk in `G` from `x` to `y`; `false` traverses an edge from `src`
to `dst`, `true` backwards. -/
def IsWalk (G : Graph V E) : V → Word E → V → Prop
  | x, [], y => x = y
  | x, (e, false) :: l, y => G.src e = x ∧ IsWalk G (G.dst e) l y
  | x, (e, true) :: l, y => G.dst e = x ∧ IsWalk G (G.src e) l y

/-- **Relabelling conjugates the transport along a walk.** -/
theorem follow_relabel (G : Graph V E) (w : Wiring E M) (g : V → Equiv.Perm (Fin M))
    {x y : V} {u : Word E} (hu : IsWalk G x u y) :
    follow (G.relabel w g) u = g y * follow w u * (g x)⁻¹ := by
  induction u generalizing x with
  | nil =>
    simp only [IsWalk] at hu
    subst hu; simp [follow]
  | cons a l ih =>
    obtain ⟨e, b⟩ := a
    cases b
    · obtain ⟨hx, hl⟩ := hu
      subst hx
      simp only [follow, Bool.false_eq_true, ite_false, ih hl, Graph.relabel]
      group
    · obtain ⟨hx, hl⟩ := hu
      subst hx
      simp only [follow, ite_true, ih hl, Graph.relabel]
      group

theorem fixed_relabel (G : Graph V E) (w : Wiring E M) (g : V → Equiv.Perm (Fin M))
    {x : V} {u : Word E} (hu : IsWalk G x u x) :
    fixed (G.relabel w g) u = fixed w u := by
  unfold fixed
  rw [follow_relabel G w g hu]
  exact card_fixed_conj _ _

theorem moved_relabel (G : Graph V E) (w : Wiring E M) (g : V → Equiv.Perm (Fin M))
    {x : V} {u : Word E} (hu : IsWalk G x u x) :
    moved (G.relabel w g) u = moved w u := by
  rw [moved_eq, moved_eq, fixed_relabel G w g hu]

/-- A word is a closed walk at some base point. -/
def IsClosed (G : Graph V E) (u : Word E) : Prop := ∃ x, IsWalk G x u x

/-- **Defects of closed face walks are gauge invariant.** -/
theorem defects_relabel (G : Graph V E) (w : Wiring E M) (g : V → Equiv.Perm (Fin M))
    (rels : List (Word E)) (hrels : ∀ u ∈ rels, IsClosed G u) :
    defects (G.relabel w g) rels = defects w rels := by
  unfold defects
  congr 1
  apply List.map_congr_left
  intro u hu
  obtain ⟨x, hx⟩ := hrels u hu
  exact moved_relabel G w g hx

/-- Concatenation of walks. -/
theorem IsWalk.append {G : Graph V E} {x y z : V} {u v : Word E}
    (hu : IsWalk G x u y) (hv : IsWalk G y v z) : IsWalk G x (u ++ v) z := by
  induction u generalizing x with
  | nil => simp only [IsWalk] at hu; subst hu; simpa using hv
  | cons a l ih =>
    obtain ⟨e, b⟩ := a
    cases b
    · exact ⟨hu.1, ih hu.2⟩
    · exact ⟨hu.1, ih hu.2⟩

/-- The reverse of a walk from `x` to `y` is a walk from `y` to `x`. -/
theorem IsWalk.rev {G : Graph V E} {x y : V} {u : Word E} (hu : IsWalk G x u y) :
    IsWalk G y (rev u) x := by
  induction u generalizing x with
  | nil => simp only [IsWalk] at hu; subst hu; simp [Faces.rev, IsWalk]
  | cons a l ih =>
    obtain ⟨e, b⟩ := a
    rw [rev_cons]
    cases b
    · obtain ⟨hx, hl⟩ := hu
      exact (ih hl).append (by simp [IsWalk, hx])
    · obtain ⟨hx, hl⟩ := hu
      exact (ih hl).append (by simp [IsWalk, hx])

/-! ### Alignment along a rooted spanning tree -/

/-- A rooted spanning tree: every non-root vertex `v` has a parent edge `edge v`
joining it to a vertex of depth `depth v - 1`; the root has depth `0` and is the
only vertex of depth `0`. The tree edges are the parent edges. -/
structure RootedTree (G : Graph V E) where
  root : V
  depth : V → ℕ
  edge : V → E
  depth_eq_zero : ∀ v, depth v = 0 ↔ v = root
  parent_edge : ∀ v, v ≠ root →
    (G.dst (edge v) = v ∧ depth (G.src (edge v)) + 1 = depth v) ∨
    (G.src (edge v) = v ∧ depth (G.dst (edge v)) + 1 = depth v)

namespace RootedTree
variable {G : Graph V E} (T : RootedTree G) [DecidableEq V]

/-- The edge set of the tree. -/
def IsTreeEdge (e : E) : Prop := ∃ v, v ≠ T.root ∧ T.edge v = e

/-- Compatibility of a sheet potential `φ` with the wiring on the tree:
`φ (dst e) = w e * φ (src e)` on every parent edge. -/
def Compatible (w : Wiring E M) (φ : V → Equiv.Perm (Fin M)) : Prop :=
  ∀ v, v ≠ T.root → φ (G.dst (T.edge v)) = w (T.edge v) * φ (G.src (T.edge v))

/-- The other end of the parent edge. -/
def parent (v : V) : V := if G.dst (T.edge v) = v then G.src (T.edge v) else G.dst (T.edge v)

theorem depth_parent {v : V} (hv : v ≠ T.root) : T.depth (T.parent v) + 1 = T.depth v := by
  unfold parent
  rcases T.parent_edge v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte]; exact h2
  · have : G.dst (T.edge v) ≠ v := fun h => G.loopless _ (h1.trans h.symm)
    simp only [this, ↓reduceIte]; exact h2

/-- Transport from the parent to `v` along the parent edge. -/
def step (w : Wiring E M) (v : V) : Equiv.Perm (Fin M) :=
  if G.dst (T.edge v) = v then w (T.edge v) else (w (T.edge v))⁻¹

/-- A potential compatible on all vertices of depth at most `k`. -/
theorem exists_compatible_le (w : Wiring E M) (k : ℕ) :
    ∃ φ : V → Equiv.Perm (Fin M), ∀ v, v ≠ T.root → T.depth v ≤ k →
      φ v = T.step w v * φ (T.parent v) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun v hv h0 => ?_⟩
    exact absurd ((T.depth_eq_zero v).mp (Nat.le_zero.mp h0)) hv
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    -- redefine on depth `k + 1` from the parents, which have depth `k`
    refine ⟨fun v => if T.depth v = k + 1 then T.step w v * φ (T.parent v) else φ v,
      fun v hv hk => ?_⟩
    have hp := T.depth_parent hv
    have hpk : T.depth (T.parent v) ≠ k + 1 := by omega
    simp only [hpk, ite_false]
    by_cases hd : T.depth v = k + 1
    · simp [hd]
    · simp only [hd, ite_false]
      exact hφ v hv (by omega)

theorem compatible_of_step {w : Wiring E M} {φ : V → Equiv.Perm (Fin M)}
    (hφ : ∀ v, v ≠ T.root → φ v = T.step w v * φ (T.parent v)) : T.Compatible w φ := by
  intro v hv
  have h := hφ v hv
  unfold step parent at h
  by_cases h1 : G.dst (T.edge v) = v
  · simp only [h1, ite_true] at h ⊢
    exact h
  · simp only [h1, ite_false] at h
    rcases T.parent_edge v hv with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact absurd h2 h1
    · rw [h2, h]; group

/-- Every wiring admits a potential compatible with it on the tree. -/
theorem exists_compatible [Finite V] (w : Wiring E M) :
    ∃ φ : V → Equiv.Perm (Fin M), T.Compatible w φ := by
  cases nonempty_fintype V
  obtain ⟨φ, hφ⟩ := T.exists_compatible_le w (univ.sup T.depth)
  exact ⟨φ, T.compatible_of_step fun v hv => hφ v hv (le_sup (mem_univ v))⟩

omit [DecidableEq V] in
/-- Relabelling by the inverse of a compatible potential makes every tree edge
carry the identity. -/
theorem relabel_tree {w : Wiring E M} {φ : V → Equiv.Perm (Fin M)} (hφ : T.Compatible w φ)
    {e : E} (he : T.IsTreeEdge e) : G.relabel w (fun v => (φ v)⁻¹) e = 1 := by
  obtain ⟨v, hv, rfl⟩ := he
  simp only [Graph.relabel, inv_inv, hφ v hv]
  group

/-- **Alignment along a spanning tree (Part I, §2.1).** For every wiring
there is a sheet relabelling `g` such that the relabelled wiring is the identity
on every tree edge, the partition function (any real couplings and fields) is
unchanged, and so is the defect count of any family of closed walks. -/
theorem tree_alignment [Fintype V] [Fintype E] (w : Wiring E M) :
    ∃ g : V → Equiv.Perm (Fin M),
      (∀ e, T.IsTreeEdge e → G.relabel w g e = 1) ∧
      (∀ (J : E → ℝ) (h : V → ℝ), G.coverZ J h (G.relabel w g) = G.coverZ J h w) ∧
      (∀ rels : List (Word E), (∀ u ∈ rels, IsClosed G u) →
        defects (G.relabel w g) rels = defects w rels) := by
  obtain ⟨φ, hφ⟩ := T.exists_compatible w
  exact ⟨fun v => (φ v)⁻¹, fun e he => T.relabel_tree hφ he,
    fun J h => G.coverZ_relabel J h w _, fun rels hr => defects_relabel G w _ rels hr⟩

theorem step_of_compatible {w : Wiring E M} {φ : V → Equiv.Perm (Fin M)}
    (hφ : T.Compatible w φ) {v : V} (hv : v ≠ T.root) :
    φ v = T.step w v * φ (T.parent v) := by
  have h := hφ v hv
  unfold step parent
  by_cases h1 : G.dst (T.edge v) = v
  · simp only [h1, ↓reduceIte] at h ⊢
    exact h
  · simp only [h1, ↓reduceIte]
    rcases T.parent_edge v hv with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact absurd h2 h1
    · rw [h2] at h; rw [h]; group

/-- A compatible potential is determined by its value at the root. -/
theorem compatible_unique {w : Wiring E M} {φ ψ : V → Equiv.Perm (Fin M)}
    (hφ : T.Compatible w φ) (hψ : T.Compatible w ψ) (h0 : φ T.root = ψ T.root) : φ = ψ := by
  have key : ∀ k, ∀ v, T.depth v = k → φ v = ψ v := by
    intro k
    induction k with
    | zero => intro v hv; rw [(T.depth_eq_zero v).mp hv]; exact h0
    | succ k ih =>
      intro v hv
      have hr : v ≠ T.root := fun h => by
        rw [h, (T.depth_eq_zero _).mpr rfl] at hv; omega
      rw [T.step_of_compatible hφ hr, T.step_of_compatible hψ hr,
        ih _ (by have := T.depth_parent hr; omega)]
  funext v
  exact key _ v rfl

/-- Normalized potentials: value `1` at the root. -/
abbrev Potential (T : RootedTree G) (M : ℕ) := {φ : V → Equiv.Perm (Fin M) // φ T.root = 1}

/-- Wirings that carry the identity on every tree edge. -/
abbrev Aligned (T : RootedTree G) (M : ℕ) := {a : Wiring E M // ∀ e, T.IsTreeEdge e → a e = 1}

theorem exists_normalized [Finite V] (w : Wiring E M) :
    ∃ φ : V → Equiv.Perm (Fin M), φ T.root = 1 ∧ T.Compatible w φ := by
  obtain ⟨φ, hφ⟩ := T.exists_compatible w
  refine ⟨fun v => φ v * (φ T.root)⁻¹, by simp, fun v hv => ?_⟩
  simp only [hφ v hv, mul_assoc]

/-- The normalized potential of a wiring. -/
def potential [Finite V] (w : Wiring E M) : T.Potential M :=
  ⟨Classical.choose (T.exists_normalized w), (Classical.choose_spec (T.exists_normalized w)).1⟩

theorem potential_compatible [Finite V] (w : Wiring E M) :
    T.Compatible w (T.potential w).1 :=
  (Classical.choose_spec (T.exists_normalized w)).2

omit [DecidableEq V] in
theorem relabel_relabel (w : Wiring E M) (g g' : V → Equiv.Perm (Fin M)) :
    G.relabel (G.relabel w g) g' = G.relabel w (fun v => g' v * g v) := by
  funext e
  simp only [Graph.relabel]
  group

/-- **The non-tree permutations are free (Part I, §2.1).** A wiring is the
same as an aligned wiring together with a normalized sheet relabelling: the map
`(a, φ) ↦ relabel a φ` is a bijection. -/
def alignEquiv [Finite V] : Wiring E M ≃ T.Aligned M × T.Potential M where
  toFun w := (⟨G.relabel w (fun v => ((T.potential w).1 v)⁻¹),
      fun _ he => T.relabel_tree (T.potential_compatible w) he⟩, T.potential w)
  invFun p := G.relabel p.1.1 p.2.1
  left_inv w := by
    simp only [relabel_relabel, mul_inv_cancel]
    funext e; simp [Graph.relabel]
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨φ, hφ0⟩⟩
    have hc : T.Compatible (G.relabel a φ) φ := by
      intro v hv
      simp only [Graph.relabel, ha _ ⟨v, hv, rfl⟩, mul_one]
      group
    have hp : (T.potential (G.relabel a φ)).1 = φ :=
      T.compatible_unique (T.potential_compatible _) hc
        ((T.potential _).2.trans hφ0.symm)
    ext1
    · apply Subtype.ext
      simp only [hp, relabel_relabel, inv_mul_cancel]
      funext e; simp [Graph.relabel]
    · exact Subtype.ext hp

/-- Counting form: `|Wiring| = |aligned wirings| · (M!)^{|V| - 1}`. -/
theorem card_wiring [Fintype V] :
    Nat.card (Wiring E M) = Nat.card (T.Aligned M) * M.factorial ^ (Fintype.card V - 1) := by
  classical
  rw [Nat.card_congr T.alignEquiv, Nat.card_prod]
  congr 1
  -- normalized potentials ≃ functions on the non-root vertices
  have e : T.Potential M ≃ ({v // v ≠ T.root} → Equiv.Perm (Fin M)) :=
    { toFun φ v := φ.1 v.1
      invFun f := ⟨fun v => if h : v = T.root then 1 else f ⟨v, h⟩, by simp⟩
      left_inv φ := by
        apply Subtype.ext; funext v
        by_cases h : v = T.root
        · subst h; simp [φ.2]
        · simp [h]
      right_inv f := by funext v; simp [v.2] }
  have hc : Fintype.card {v // v ≠ T.root} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin, hc]

omit [DecidableEq V] in
/-- Distinct non-root vertices have distinct parent edges. -/
theorem edge_injective {v v' : V} (hv : v ≠ T.root) (hv' : v' ≠ T.root)
    (he : T.edge v = T.edge v') : v = v' := by
  by_contra hne
  rcases T.parent_edge v hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases T.parent_edge v' hv' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [he] at h1 h2
  · exact hne (h1.symm.trans h3)
  · rw [h3] at h2; rw [h1] at h4; omega
  · rw [h3] at h2; rw [h1] at h4; omega
  · exact hne (h1.symm.trans h3)

omit [DecidableEq V] in
/-- A spanning tree has `|V| - 1` edges. -/
theorem card_treeEdges [Fintype V] :
    Nat.card {e // T.IsTreeEdge e} = Fintype.card V - 1 := by
  classical
  have e : {v // v ≠ T.root} ≃ {e // T.IsTreeEdge e} :=
    Equiv.ofBijective (fun v => ⟨T.edge v.1, v.1, v.2, rfl⟩)
      ⟨fun a b h => Subtype.ext (T.edge_injective a.2 b.2 (congrArg Subtype.val h)),
       fun ⟨_, v, hv, he⟩ => ⟨⟨v, hv⟩, Subtype.ext he⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

omit [DecidableEq V] in
/-- Aligned wirings are free on the non-tree edges. -/
def alignedEquiv : T.Aligned M ≃ ({e // ¬ T.IsTreeEdge e} → Equiv.Perm (Fin M)) := by
  classical
  exact
  { toFun a e := a.1 e.1
    invFun f := ⟨fun e => if h : T.IsTreeEdge e then 1 else f ⟨e, h⟩, fun e he => by simp [he]⟩
    left_inv a := by
      apply Subtype.ext; funext e
      by_cases h : T.IsTreeEdge e
      · simp [h, a.2 e h]
      · simp [h]
    right_inv f := by funext e; simp [e.2] }

omit [DecidableEq V] in
/-- **`r = |E| - |V| + 1` free permutations.** The aligned wirings number
`(M!)^{|E| - (|V| - 1)}`. -/
theorem card_aligned [Fintype V] [Fintype E] :
    Nat.card (T.Aligned M) = M.factorial ^ (Fintype.card E - (Fintype.card V - 1)) := by
  classical
  have hc : Nat.card {e // ¬ T.IsTreeEdge e} = Fintype.card E - (Fintype.card V - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← T.card_treeEdges,
      Nat.card_eq_fintype_card]
  rw [Nat.card_congr T.alignedEquiv, Nat.card_fun, hc, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

end RootedTree

end IsingGraphCovers.Faces
