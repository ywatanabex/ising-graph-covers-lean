module
public import IsingGraphCovers.Paper04.DiamondCells

/-! Replacing an edge by a diamond preserves connectivity. The new label is zero. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

variable {m : ℕ} {w : Wiring E m}

def splice (w : Wiring E m) (e : E) (i : Fin m) : Wiring E (m+1) :=
  fun a => Equiv.Perm.decomposeFin.symm (if a = e then (w a i).succ else 0, w a)

theorem along (w : Wiring E m) (e : E) (i : Fin m) :
    splice w e i e 0 = (w e i).succ ∧ splice w e i e i.succ = 0 := by
  simp [splice]

theorem untouched (w : Wiring E m) (e a : E) (i k : Fin m) (h : a ≠ e ∨ k ≠ i) :
    splice w e i a k.succ = (w a k).succ := by
  by_cases eq : a = e
  · subst a
    have ne := h.resolve_left (not_not.mpr rfl)
    simp [splice,Equiv.swap_apply_def,ne]
  simp [splice,eq]

theorem new_mark (w : Wiring E m) (e : E) (i : Fin m) :
    (e,fun _ => 0) ∈ marksIn (splice w e i) := by
  apply (mem_filter_univ _).mpr
  change Fits _ (fun _ => 0) (shape e)
  intro a ha
  simp [splice,(mem_erase.mp ha).1]

theorem recover {v : Wiring E m} {e : E} {i k : Fin m}
    (eq : splice w e i = splice v e k) : w = v ∧ i = k := by
  have h : w = v := by
    funext a
    exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective (congrFun eq a))
  subst v
  refine ⟨rfl,(w e).injective (Fin.succ_injective _ ?_)⟩
  rw [← (along w e i).1,eq,(along w e k).1]

set_option maxHeartbeats 1000000 in
private theorem links : ∀ e : E, ∀ S : Finset V, compatible (shape e) (shape e) S →
    ∀ u v, u ∈ S ↔ v ∈ S := by
  unfold compatible
  decide

theorem splice_connected (hc : (base.lift w).support.Connected) (e : E) (i : Fin m) :
    (base.lift (splice w e i)).support.Connected := by
  let H := base.lift (splice w e i)
  let P := H.support.Reachable (base.src e,0)
  have edge (a : E) (j : Fin (m+1)) :
      P (base.src a,j) ↔ P (base.dst a,splice w e i a j) := by
    have h : H.support.Adj (base.src a,j) (base.dst a,splice w e i a j) :=
      ⟨(a,j),.inl ⟨rfl,rfl⟩⟩
    exact ⟨fun p => p.trans h.reachable,fun p => p.trans h.reachable.symm⟩
  have zero (v : V) : P (v,0) := by
    let S := univ.filter fun u : V => P (u,0)
    have comp : compatible (shape e) (shape e) S := by
      intro a ha
      have b : splice w e i a 0 = 0 :=
        (show Fits (splice w e i) (fun _ => 0) (shape e) from
          (mem_filter.mp (new_mark w e i)).2) a (mem_inter.mp ha).1
      simp only [S,mem_filter_univ]
      simpa only [b] using edge a 0
    exact (mem_filter.mp ((links e S comp (base.src e) v).mp
      ((mem_filter_univ _).mpr SimpleGraph.Reachable.rfl))).2
  let Q := fun p : V × Fin m => P (p.1,p.2.succ)
  have old (a : E) (j : Fin m) :
      Q (base.src a,j) ↔ Q (base.dst a,w a j) := by
    change P (_,_) ↔ P (_,_)
    by_cases h : a ≠ e ∨ j ≠ i
    · simpa only [untouched w e a i j h] using edge a j.succ
    push Not at h
    obtain ⟨r,t⟩ := h
    subst a j
    have l := edge e i.succ
    have r := edge e 0
    rw [(along w e i).2] at l
    rw [(along w e i).1] at r
    exact iff_of_true (l.mpr (zero _)) (r.mp (zero _))
  have start : Q (base.src e,i) := by
    have l := edge e i.succ
    rw [(along w e i).2] at l
    exact l.mpr (zero _)
  have reach (x y) (r : (base.lift w).support.Reachable x y) : Q x → Q y := by
    obtain ⟨p⟩ := r
    clear start
    induction p with
    | nil => exact id
    | cons h _ ih =>
      apply Function.comp ih
      rcases h with ⟨⟨a,j⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (old a j).mp
      exact (old a j).mpr
  have all : ∀ x, P x := by
    rintro ⟨v,k⟩
    cases k using Fin.cases with
    | zero => exact zero _
    | succ k => exact reach _ (v,k) (hc.preconnected _ _) start
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

end IsingGraphCovers.Tetrahedron.Diamond
