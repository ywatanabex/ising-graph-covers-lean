module
public import IsingGraphCovers.Paper01.Transitivity

/-! Tree-aligned cover isomorphisms and the free action of deck transformations. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

variable {D : Type}

def rename (g : Equiv.Perm (Fin m)) (w : Wiring D m) : Wiring D m :=
  fun e => g * w e * g⁻¹

theorem rename_apply (g : Equiv.Perm (Fin m)) (w : Wiring D m) (e : D) (i : Fin m) :
    rename g w e (g i) = g (w e i) := by simp [rename]

@[simp] theorem rename_one (w : Wiring D m) : rename 1 w = w := by
  funext e
  simp [rename]

theorem rename_mul (g h : Equiv.Perm (Fin m)) (w : Wiring D m) :
    rename (g*h) w = rename g (rename h w) := by
  funext e
  simp [rename,mul_assoc]

theorem renamed_single {w : Wiring D m} (hw : Single w) (g : Equiv.Perm (Fin m)) :
    Single (rename g w) := by
  refine ⟨hw.1,fun P hp i j => ?_⟩
  obtain ⟨a,rfl⟩ := g.surjective i
  obtain ⟨b,rfl⟩ := g.surjective j
  exact hw.2 (P ∘ g) (fun e i => by simpa [rename_apply] using hp e (g i)) a b

theorem rename_lift (T : RootedTree G) (w : Wiring (Chord T) m) (g : Equiv.Perm (Fin m)) :
    liftTuple T (rename g w) = G.relabel (liftTuple T w) (fun _ => g) := by
  funext e
  by_cases he : T.IsTreeEdge e <;>
    simp [liftTuple,RootedTree.alignedEquiv,he,Graph.relabel,rename]

theorem aligned_iso (T : RootedTree G) (w v : Wiring (Chord T) m) (g : V → Equiv.Perm (Fin m)) :
    G.relabel (liftTuple T w) g = liftTuple T v ↔
      (∀ x, g x = g T.root) ∧ rename (g T.root) w = v := by
  have inj : Function.Injective (liftTuple (M := m) T) :=
    fun _ _ h => T.alignedEquiv.symm.injective (Subtype.ext h)
  constructor
  · intro h
    have c := tree_constant T g (fun e he => by
      have a := congrFun h e
      simpa [Graph.relabel,liftTuple,RootedTree.alignedEquiv,he,mul_inv_eq_one] using a)
    refine ⟨c,inj ?_⟩
    rw [rename_lift,← h]
    exact congrArg _ (funext c).symm
  rintro ⟨c,h⟩
  exact (congrArg (G.relabel (liftTuple T w)) (funext c)).trans
    ((rename_lift ..).symm.trans (congrArg _ h))

def deck (w : Wiring D m) :=
  Finset.univ.filter fun g => rename g w = w

theorem mem_deck {w : Wiring D m} {g : Equiv.Perm (Fin m)} :
    g ∈ deck w ↔ rename g w = w := Finset.mem_filter_univ _

theorem deck_pos (w : Wiring D m) : 0 < (deck w).card :=
  Finset.card_pos.mpr ⟨1,(Finset.mem_filter_univ _).mpr (rename_one _)⟩

theorem deck_bound {w : Wiring D m} (h : Single w) : (deck w).card ≤ m := by
  let i : Fin m := ⟨0,h.1⟩
  have comm (g) (hg : g ∈ deck w) (e : D) (a : Fin m) : g (w e a) = w e (g a) := by
    rw [← rename_apply,(Finset.mem_filter.mp hg).2]
  apply le_trans (b := (Finset.univ : Finset (Fin m)).card) _ (by simp)
  refine Finset.card_le_card_of_injOn (fun g => g i) (fun _ _ => Finset.mem_univ _) ?_
  intro g hg f hf he
  apply Equiv.ext
  intro j
  refine h.2 (fun a => g a = f a) ?_ i j he
  intro e a
  simp only [comm g hg,comm f hf,Equiv.apply_eq_iff_eq]

end IsingGraphCovers.Orbits
