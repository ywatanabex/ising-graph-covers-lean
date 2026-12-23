module
public import IsingGraphCovers.Paper04.InsertionCount
public import IsingGraphCovers.Paper04.FixedTrial

/-! A transitive coordinate on each chord excludes every diamond in the star gauge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Residual Faces
variable {m : ℕ}

theorem single_moves (hm : 1 < m) {u : Wiring Unit m} (hu : Single u) (i : Fin m) :
    u () i ≠ i := by
  intro h
  have st : Stable u (· = i) := fun _ j => by
    change u () j = i ↔ j = i
    exact ⟨fun e => (u ()).injective (e.trans h.symm),fun e => e ▸ h⟩
  have all (j : Fin m) : j = i := hu.2 _ st i j rfl
  have eq := (all ⟨0,by omega⟩).trans (all ⟨1,hm⟩).symm
  exact Nat.zero_ne_one (congrArg Fin.val eq)

private theorem triangle (a : E) : ∃ e i j : E, e ∈ shape a ∧ i ∈ shape a ∧ j ∈ shape a ∧
    ¬(tree 0).IsTreeEdge e ∧ (tree 0).IsTreeEdge i ∧ (tree 0).IsTreeEdge j ∧
    base.src i = base.src j ∧ base.dst i = base.src e ∧ base.dst j = base.dst e := by
  fin_cases a <;> unfold RootedTree.IsTreeEdge <;> decide

theorem seed_profile (t : Wiring Three m) (free : ∀ e i, t e i ≠ i) :
    profile (liftTuple (tree 0) t) = 0 := by
  let w := liftTuple (tree 0) t
  have no : marksIn w = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨a,p⟩ hp
    have fit : Fits w p (shape a) := (mem_filter.mp hp).2
    obtain ⟨e,i,j,he,hi,hj,ec,it,jt,ij,ie,je⟩ := triangle a
    have x : p (base.src i) = p (base.dst i) := by
      simpa [w,liftTuple,RootedTree.alignedEquiv,it] using fit i hi
    have y : p (base.src j) = p (base.dst j) := by
      simpa [w,liftTuple,RootedTree.alignedEquiv,jt] using fit j hj
    rw [ij,ie,y,je] at x
    apply free ⟨e,ec⟩ (p (base.src e))
    simpa [w,liftTuple,RootedTree.alignedEquiv,ec,x] using fit e he
  funext e
  change ((marksIn w).filter _).card = 0
  simp [no]

def triple (p : Wiring Unit m × Wiring Unit m × Wiring Unit m) : Wiring Three m :=
  fun e => if e = third then p.1 () else if e = fourth then p.2.1 () else p.2.2 ()

theorem triple_injective : Function.Injective (triple (m := m)) := by
  intro p q h
  have e := congrFun h third
  have f := congrFun h fourth
  have g := congrFun h fifth
  simp only [triple,ite_true,show fourth ≠ third by decide,show fifth ≠ third by decide,
    show fifth ≠ fourth by decide,ite_false] at e f g
  exact Prod.ext (funext fun () => e) (Prod.ext (funext fun () => f) (funext fun () => g))

theorem seed_size (hm : 1 < m) :
    (m.factorial:ℝ)^6 ≤ (m:ℝ)^3 * (population m 0).card := by
  let S := transitive Unit m
  let A := univ.filter fun t : Wiring Three m => liftTuple (tree 0) t ∈ population m 0
  have lower : (S ×ˢ (S ×ˢ S)).card ≤ A.card := by
    apply card_le_card_of_injOn triple _ triple_injective.injOn
    rintro ⟨u,v,z⟩ hp
    obtain ⟨h,k⟩ := mem_product.mp hp
    have hu : Single u := (mem_filter.mp h).2
    have hv : Single v := (mem_filter.mp (mem_product.mp k).1).2
    have hz : Single z := (mem_filter.mp (mem_product.mp k).2).2
    apply (mem_filter_univ _).mpr
    refine (mem_filter_univ _).mpr ⟨(connected_tuple _ _).mpr ⟨hu.1,?_⟩,seed_profile _ ?_⟩
    · intro P st
      apply hu.2
      intro _ i
      simpa [triple] using st third i
    intro e i
    simp only [triple]
    split_ifs
    · exact single_moves hm hu i
    · exact single_moves hm hv i
    exact single_moves hm hz i
  have eq := align_invariant (tree 0)
    (fun w => if w ∈ population m 0 then (1:ℝ) else 0) (by
      intro w g
      simp only [population,mem_filter,mem_univ,true_and,connected_relabel,relabel_profile])
  simp only [Residual.mean,← sum_filter,sum_const,nsmul_eq_mul,mul_one,denom,chords _ conn,rank,
    E,Fintype.card_fin,filter_mem_eq_inter,univ_inter] at eq
  change (↑(population m 0).card : ℝ) / (m.factorial:ℝ)^6 = (A.card:ℝ)/(m.factorial:ℝ)^3 at eq
  rw [card_product,card_product] at lower
  have lo : (S.card:ℝ)^3 ≤ A.card := by
    rw [show (S.card:ℝ)^3 = S.card*(S.card*(S.card:ℝ)) by ring]
    exact_mod_cast lower
  have cy : (m.factorial:ℝ) ≤ S.card*(m:ℝ) := by
    exact_mod_cast (by simpa using connected_count () (by omega : 0 < m) :
      m.factorial ≤ S.card*m)
  have eq' := (div_eq_div_iff (by positivity) (by positivity)).mp eq
  apply le_of_mul_le_mul_right _ (show 0 < (m.factorial:ℝ)^3 by positivity)
  calc
    _ = (m.factorial:ℝ)^3 * (m.factorial:ℝ)^6 := by ring
    _ ≤ ((S.card:ℝ)*m)^3 * (m.factorial:ℝ)^6 := by gcongr
    _ ≤ (m:ℝ)^3 * (A.card * (m.factorial:ℝ)^6) := by
      rw [mul_pow,mul_comm _ ((m:ℝ)^3),mul_assoc]
      gcongr
    _ = _ := by rw [← eq']; ring

end IsingGraphCovers.Tetrahedron.Diamond
