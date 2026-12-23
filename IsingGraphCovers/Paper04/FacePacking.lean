module
public import IsingGraphCovers.Paper04.RecoverFaces

/-! Four disjoint families contribute their full triangle weight. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.FourFaces
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Faces Residual
variable {m k : ℕ} {a : Plan m k} {w : Wiring Three m} {J : ℝ}

def shape : V → Edges := ![{0,1,3},{0,2,4},{1,2,5},{3,4,5}]
def slot : V → V → E := ![fun _ => 0,fun _ => 1,fun _ => 2,![3,3,4,5]]

theorem shape_mem (v : V) : shape v ∈ faces := by fin_cases v <;> decide
theorem source (v x : V) : parent (slot v x) = v := by fin_cases v <;> fin_cases x <;> decide

def pos (a : Plan m k) (i : V × Fin k) (v : V) := a (slot i.1 v,i.2)

theorem event.fit (h : event a w) (i : V × Fin k) :
    Fits (liftTuple (tree 0) w) (pos a i) (shape i.1) := by
  have e0 : (tree 0).IsTreeEdge 0 := by unfold RootedTree.IsTreeEdge; decide
  have e1 : (tree 0).IsTreeEdge 1 := by unfold RootedTree.IsTreeEdge; decide
  have e2 : (tree 0).IsTreeEdge 2 := by unfold RootedTree.IsTreeEdge; decide
  have chord (e : Three) : liftTuple (tree 0) w e.val = w e := by
    simp [liftTuple,RootedTree.alignedEquiv,e.property]
  rcases i with ⟨v,j⟩
  intro e he
  fin_cases v
  · change e ∈ ({0,1,3} : Edges) at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e0]; rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e1]; rfl
    exact (congrArg (fun f : Perm m => f (a (0,j))) (chord third)).trans (h.1.1 j)
  · change e ∈ ({0,2,4} : Edges) at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e0]; rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e2]; rfl
    exact (congrArg (fun f : Perm m => f (a (1,j))) (chord fourth)).trans (h.2.2.1 j)
  · change e ∈ ({1,2,5} : Edges) at he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e1]; rfl
    · simp [liftTuple,RootedTree.alignedEquiv,e2]; rfl
    exact (congrArg (fun f : Perm m => f (a (2,j))) (chord fifth)).trans (h.2.1.1 j)
  change e ∈ ({3,4,5} : Edges) at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact (congrArg (fun f : Perm m => f (a (3,j))) (chord third)).trans (h.1.2.1 j)
  · exact (congrArg (fun f : Perm m => f (a (3,j))) (chord fourth)).trans (h.2.2.2.1 j)
  exact (congrArg (fun f : Perm m => f (a (4,j))) (chord fifth)).trans (h.2.1.2.1 j)

theorem event.gain (h : event a w) (H : Law J) (ht : 0 < tanh J) :
    4*k*aTri (tanh J) ≤ base.gain (couplings J) 0 (P J) (liftTuple (tree 0) w) := by
  let u := liftTuple (tree 0) w
  let C := fun i : V × Fin k => copySet (pos a i) (shape i.1)
  have eq : Restricted.part (base.lift u) (univ.biUnion C) (tanh J) =
      exp ((univ : Finset (V × Fin k)).card * aTri (tanh J)) := by
    apply pack
    · intro i _ j _ ne
      by_contra no
      obtain ⟨_,v,_,hv⟩ := contact (h.fit i) (h.fit j) no
      obtain ⟨x,y⟩ := Prod.mk.inj (a.injective (show pos a i v = pos a j v from
        (mem_filter.mp hv).2))
      exact ne (Prod.ext ((source i.1 v).symm.trans ((congrArg parent x).trans (source j.1 v))) y)
    intro i _
    unfold C u
    rw [(h.fit i).part,polynomial (mem_union_left _ (shape_mem _)),marks,ite_eq_left (shape_mem _),
      aTri,exp_log (by positivity)]
    norm_num
  have l := Restricted.lower (base.lift u) (univ.biUnion C) ht.le
  rw [eq,H.gas,exp_le_exp] at l
  simpa [V] using l

end IsingGraphCovers.Tetrahedron.FourFaces
