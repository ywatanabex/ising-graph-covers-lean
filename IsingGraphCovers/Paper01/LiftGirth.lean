module
public import IsingGraphCovers.Paper01.EvenGas

/-! A base forest criterion for girth in every lift, and an explicit degree
bound in the intersection graph of the lifted shortest circuits. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open CycleLift Hidden Finset
variable {V E : Type} {m : ℕ} (G : Graph V E)

def Leaf (A : Finset E) (a : E) (v : V) :=
  ∀ e ∈ A, G.src e = v ∨ G.dst e = v → e = a

/-- Every nonempty set of fewer than g base edges has a leaf. -/
def ForestBelow (g : ℕ) :=
  ∀ A : Finset E, A.Nonempty → A.card < g →
    ∃ a ∈ A, Leaf G A a (G.src a) ∨ Leaf G A a (G.dst a)

variable [DecidableEq V]

theorem leaf_src {A : Finset E} {a : E} (ha : a ∈ A)
    (hh : Leaf G A a (G.src a)) : degree G A (G.src a) = 1 := by
  classical
  have h1 : A.filter (fun e => G.src e = G.src a) = {a} := by
    ext e
    rw [mem_filter,Finset.mem_singleton]
    exact ⟨fun h => hh e h.1 (.inl h.2),fun h => h.symm ▸ ⟨ha,rfl⟩⟩
  have h2 : A.filter (fun e => G.dst e = G.src a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have := hh e he (.inr h)
    subst e
    exact G.loopless _ h.symm
  simp [degree,h1,h2]

theorem leaf_dst {A : Finset E} {a : E} (ha : a ∈ A)
    (hh : Leaf G A a (G.dst a)) : degree G A (G.dst a) = 1 := by
  classical
  have h2 : A.filter (fun e => G.dst e = G.dst a) = {a} := by
    ext e
    rw [mem_filter,Finset.mem_singleton]
    exact ⟨fun h => hh e h.1 (.inr h.2),fun h => h.symm ▸ ⟨ha,rfl⟩⟩
  have h1 : A.filter (fun e => G.src e = G.dst a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have := hh e he (.inl h)
    subst e
    exact G.loopless _ h
  simp [degree,h1,h2]

variable {G}

theorem no_leaf [DecidableEq E] (w : Wiring E m) {C : Inputs E m}
    (h : IsCircuit (G.lift w) C) {a} (ha : a ∈ C.image Prod.fst)
    (leaf : Leaf G (C.image Prod.fst) a (G.src a) ∨ Leaf G (C.image Prod.fst) a (G.dst a)) :
    False := by
  obtain ⟨⟨e,i⟩,he,rfl⟩ := mem_image.mp ha
  have mem (d j) (hd : (d,j) ∈ C) : d ∈ C.image Prod.fst := mem_image.mpr ⟨(d,j),hd,rfl⟩
  rcases leaf with a|a
  · have hl : Leaf (G.lift w) C (e,i) ((G.lift w).src (e,i)) := by
      rintro ⟨d,j⟩ hd (eq|eq)
      · have de : d = e := a _ (mem _ _ hd) (.inl (congrArg Prod.fst eq))
        exact Prod.ext de (show j = i from congrArg Prod.snd eq)
      have de : d = e := a _ (mem _ _ hd) (.inr (congrArg Prod.fst eq))
      subst d
      exact (G.loopless _ (congrArg Prod.fst eq.symm)).elim
    have ev := h.2.1 ((G.lift w).src (e,i))
    rw [leaf_src _ he hl] at ev
    simp at ev
  have hl : Leaf (G.lift w) C (e,i) ((G.lift w).dst (e,i)) := by
    rintro ⟨d,j⟩ hd (eq|eq)
    · have de : d = e := a _ (mem _ _ hd) (.inl (congrArg Prod.fst eq))
      subst d
      exact (G.loopless _ (congrArg Prod.fst eq)).elim
    have de : d = e := a _ (mem _ _ hd) (.inr (congrArg Prod.fst eq))
    subst d
    exact Prod.ext rfl ((w e).injective (congrArg Prod.snd eq))
  have ev := h.2.1 ((G.lift w).dst (e,i))
  rw [leaf_dst _ he hl] at ev
  simp at ev

theorem proj_size [DecidableEq E] {g : ℕ} (hg : ForestBelow G g)
    (w : Wiring E m) {C : Inputs E m} (h : IsCircuit (G.lift w) C) :
    g ≤ (C.image Prod.fst).card := by
  by_contra! hh
  obtain ⟨a,ha,leaf⟩ := hg _ (h.1.image Prod.fst) hh
  exact no_leaf w h ha leaf

theorem ForestBelow.lift {g : ℕ} (hg : ForestBelow G g)
    (w : Wiring E m) {C : Inputs E m} (h : IsCircuit (G.lift w) C) : g ≤ C.card := by
  classical
  exact (proj_size hg w h).trans Finset.card_image_le

variable [Fintype E] [DecidableEq E]

def overlap (E : Type) [Fintype E] (g : ℕ) :=
  g * Fintype.card (Option (E × Bool)) ^ g

theorem overlap_le (w : Wiring E m) {g : ℕ} {C : Inputs E m}
    (hc : C ∈ shortest (G.lift w) g) :
    ((shortest (G.lift w) g).filter (fun D => ¬Disjoint C D)).card ≤ overlap E g := by
  let B := shortest (G.lift w) g
  let touch := fun a => B.filter fun D => a ∈ D
  have sub : (B.filter fun D => ¬Disjoint C D) ⊆ C.biUnion touch := by
    intro D h
    obtain ⟨hd,hn⟩ := mem_filter.mp h
    obtain ⟨a,ha,h'⟩ := Finset.not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hd,h'⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  unfold overlap
  have hcard := (mem_filter.mp hc).2
  calc
    _ ≤ ∑ _ ∈ C, Fintype.card (Option (E × Bool)) ^ g := by
      refine sum_le_sum fun a _ => ?_
      have h := through (G := G) (w := w) (touch a) a g (by
        intro A hA
        obtain ⟨hA,ha⟩ := mem_filter.mp hA
        obtain ⟨hA,e⟩ := mem_filter.mp hA
        exact ⟨(mem_filter.mp hA).2,ha,e.le⟩)
      unfold alphabet at h
      exact_mod_cast h
    _ = _ := by simp [hcard]

end IsingGraphCovers.Circuit
