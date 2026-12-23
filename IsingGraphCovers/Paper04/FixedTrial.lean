module
public import IsingGraphCovers.Paper04.TriangleGain
public import IsingGraphCovers.Paper04.FirstCorrection

/-! Positive fixed-point moments of one chord and a packing of a single face. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Finset Residual Faces
variable {m : ℕ} {J q : ℝ}

theorem fixed_trial (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) :
    (1+(exp b-1)/m)^m ≤ Residual.mean univ (fun t : Wiring Unit m =>
      exp (b*(fixed t).card)) := by
  let v := exp b-1
  have hv : 0 ≤ v := sub_nonneg.mpr (one_le_exp hb)
  have a : 0 < (m:ℝ) := by positivity
  have e (w : Wiring Unit m) :
      exp (b*(fixed w).card) = ∑ s : Finset (Fin m), if s ⊆ fixed w then v^s.card else 0 := by
    rw [← Finset.sum_filter]
    have h : univ.filter (fun s => s ⊆ fixed w) = (fixed w).powerset := by ext; simp
    rw [h,mul_comm,exp_natCast_mul]
    simpa [v] using (prod_one_add (f := fun _ => v) (fixed w))
  have eq : (1+v/m)^m = ∑ s : Finset (Fin m), (v/m)^s.card := by
    simpa [div_pow] using prod_one_add (f := fun _ => v/m) (univ : Finset (Fin m))
  simp_rw [Residual.mean,e]
  rw [eq,sum_comm,Finset.sum_div]
  apply sum_le_sum
  intro s _
  rw [← sum_filter,sum_const,nsmul_eq_mul,fixed_card,denom,Fintype.card_unit,pow_one,pow_one,
    div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have f : (m.factorial:ℝ) ≤ (m-s.card).factorial * (m:ℝ)^s.card := by
    exact_mod_cast (Nat.factorial_mul_descFactorial (show s.card ≤ m by
        simpa using s.card_le_univ)).symm.trans_le
        (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow m s.card))
  linarith [mul_le_mul_of_nonneg_left f (pow_nonneg hv s.card)]

abbrev Three := Chord (tree 0)
def third : Three := ⟨3,by unfold RootedTree.IsTreeEdge; decide⟩
def fourth : Three := ⟨4,by unfold RootedTree.IsTreeEdge; decide⟩
def fifth : Three := ⟨5,by unfold RootedTree.IsTreeEdge; decide⟩

def insertTrial (p : Wiring (Fin 2) m × Wiring Unit m) : Wiring Three m :=
  fun e => if e = third then p.2 () else if e = fourth then p.1 0 else p.1 1

theorem trial_injective : Function.Injective (insertTrial (m := m)) := by
  intro p q h
  have e := congrFun h third
  have f := congrFun h fourth
  have g := congrFun h fifth
  simp only [insertTrial,ite_true,show fourth ≠ third by decide,show fifth ≠ third by decide,
    show fifth ≠ fourth by decide,ite_false] at e f g
  exact Prod.ext (funext fun i => by fin_cases i; exact f; exact g) (funext fun () => e)

theorem trial_free {p : Wiring (Fin 2) m × Wiring Unit m} (hp : p.1 ∈ free (Fin 2) m) :
    insertTrial p ∈ free Three m := by
  refine (mem_filter_univ _).mpr (eq_empty_of_forall_notMem fun i hi => ?_)
  have f := (mem_fixed ..).mp hi fourth
  have g := (mem_fixed ..).mp hi fifth
  simp only [insertTrial,show fourth ≠ third by decide,show fifth ≠ third by decide,
    show fifth ≠ fourth by decide,ite_true,ite_false] at f g
  have k : i ∈ fixed p.1 := (mem_fixed ..).mpr (fun j => by fin_cases j; exact f; exact g)
  rw [(mem_filter.mp hp).2] at k
  exact notMem_empty i k

theorem trial_gain (H : Law J) (ht : 0 < tanh J) (p : Wiring (Fin 2) m × Wiring Unit m) :
    aTri (tanh J) * (fixed p.2).card ≤
      base.gain (couplings J) 0 (P J) (liftTuple (tree 0) (insertTrial p)) := by
  let w := liftTuple (tree 0) (insertTrial p)
  let A : Edges := {0,1,3}
  have fa : A ∈ faces := by decide
  let f := fun i : Fin m => copySet (fun _ => i) A
  have fit (i) (hi : i ∈ fixed p.2) : Fits w (fun _ => i) A := by
    intro e he
    simp only [A,mem_insert,mem_singleton] at he
    have e0 : (tree 0).IsTreeEdge 0 := by unfold RootedTree.IsTreeEdge; decide
    have e1 : (tree 0).IsTreeEdge 1 := by unfold RootedTree.IsTreeEdge; decide
    have e3 : ¬(tree 0).IsTreeEdge 3 := third.property
    rcases he with rfl|rfl|rfl
    · simp [w,liftTuple,RootedTree.alignedEquiv,e0]
    · simp [w,liftTuple,RootedTree.alignedEquiv,e1]
    simpa [w,liftTuple,RootedTree.alignedEquiv,e3,insertTrial,third] using (mem_fixed ..).mp hi ()
  have k : Restricted.part (base.lift w) ((fixed p.2).biUnion f) (tanh J) =
      exp ((fixed p.2).card * aTri (tanh J)) := by
    apply pack
    · intro i hi j hj ne
      by_contra no
      obtain ⟨_,v,_,h⟩ := contact (fit i hi) (fit j hj) no
      exact ne (mem_filter.mp h).2
    intro i hi
    unfold f
    rw [(fit i hi).part,polynomial (mem_union_left _ fa),marks,ite_eq_left fa,aTri,
      exp_log (by positivity)]
    norm_num
  have l := Restricted.lower (base.lift w) ((fixed p.2).biUnion f) ht.le
  rw [k,H.gas,exp_le_exp,mul_comm] at l
  exact l

end IsingGraphCovers.Tetrahedron
