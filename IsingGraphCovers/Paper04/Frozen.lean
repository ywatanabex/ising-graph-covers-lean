module
public import IsingGraphCovers.Paper04.CompletionBound
public import IsingGraphCovers.Paper04.ConditionalMoment

/-! The prescribed diamonds form a closed subgraph. An admissible shuffle may not alter any of their edges. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Circuit Restricted Hidden
variable {m : ℕ} {d : E → ℕ} {w : Wiring E m} {t : ℝ}

def block (p : Mark m) := copySet p.2 (shape p.1)
def core (w : Wiring E m) := (marksIn w).biUnion block

theorem core_closed (no : ¬base.HasSheet w) : Closed w (core w) := by
  suffices h : ∀ s ⊆ marksIn w, Closed w (s.biUnion block) from h _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ => .inr (by simp [Apart,vertices])
  | @insert p s _ ih =>
    intro sub
    rw [biUnion_insert]
    exact (sealed no (mem_filter.mp (sub (mem_insert_self ..))).2
      (mem_image.mpr ⟨p.1,mem_univ _,rfl⟩)).join
        (ih (fun _ h => sub (mem_insert_of_mem h)))

theorem core_weight (no : ¬base.HasSheet w) (ht : 0 < t) :
    part (base.lift w) (core w) t = exp (aDia t * count (profile w)) := by
  rw [count_eq,mul_comm]
  apply pack
  · intro p hp q hq ne
    by_contra touch
    obtain ⟨_,i,_,hi⟩ := contact (mem_filter.mp hp).2 (mem_filter.mp hq).2 touch
    exact ne (unique no hp hq ⟨i,hi⟩)
  intro p hp
  have h : shape p.1 ∈ pieces := mem_union_right _ (mem_image.mpr ⟨p.1,mem_univ _,rfl⟩)
  have k : ∀ i, marks (shape i) = 2 := by decide
  rw [block,((mem_filter.mp hp).2 : Fits w p.2 (shape p.1)).part,
    polynomial h,k,aDia,exp_log (by positivity)]
  norm_num

theorem preserves (a : Placement m d) (hw : w ∈ completions a)
    {S : SetOf m} (dis : Disjoint (core w) S) (u : Wiring E m) (hu : Agree S w u) :
    u ∈ completions a := by
  rw [realizes] at hw ⊢
  intro j
  apply (mem_filter_univ _).mpr
  intro e he
  have h := (mem_filter.mp (hw j)).2
  have mem : copyEdge (fun v => a v j) e ∈ core w :=
    mem_biUnion.mpr ⟨_,hw j,mem_image_of_mem _ he⟩
  rw [hu e _ (disjoint_left.mp dis mem)]
  exact h e he

theorem extra (no : ¬base.HasSheet w) (ht : 0 < t) (ht' : t < 1) :
    ∃ L F, core w ⊆ L ∧ Disjoint (core w) F ∧
      (∀ C ∈ shortest (base.lift w) 3, C ⊆ L) ∧ Reserved w L F ∧
      part (base.lift w) L t ≤ exp (aDia t * count (profile w) + aTri t * F.card) := by
  let Good := fun L => core w ⊆ L ∧ Closed w L ∧ ∃ F, Disjoint (core w) F ∧ Reserved w L F ∧
      part (base.lift w) L t ≤ exp (aDia t * count (profile w) + aTri t * F.card)
  have ne : (univ.filter Good).Nonempty := by
    refine ⟨core w,(mem_filter_univ _).mpr ⟨Finset.Subset.refl _,core_closed no,∅,by simp,?_,?_⟩⟩
    · simp [Reserved]
    simp [core_weight no ht]
  obtain ⟨L,hL,best⟩ := exists_max_image _ Finset.card ne
  obtain ⟨sub,cl,F,dis,res,le⟩ := (mem_filter.mp hL).2
  refine ⟨L,F,sub,dis,?_,res,le⟩
  intro C hc
  by_contra out
  obtain ⟨s,A,fit,pa,cl',ap,cs⟩ := add_piece no cl hc out
  have face : A ∈ faces := by
    rcases mem_union.mp pa with fa|da
    · exact fa
    obtain ⟨i,_,rfl⟩ := mem_image.mp da
    have mem : (i,s) ∈ marksIn w := (mem_filter_univ _).mpr fit
    exact (out (cs.trans ((subset_biUnion_of_mem block mem).trans sub))).elim
  obtain ⟨D,rd,_,du⟩ := reserve_piece ht ht' fit pa
  have wt : part (base.lift w) (copySet s A) t = exp (aTri t) := by
    rw [fit.part,polynomial pa,marks,ite_eq_left face,aTri,exp_log (by positivity)]
    norm_num
  have one : 1 ≤ D.card := by
    by_contra! bad
    rw [wt,show D.card = 0 by omega,Nat.cast_zero,mul_zero,exp_le_exp] at du
    exact (aTri_pos ht).not_ge du
  have ed := edges_disjoint _ ap
  have good : Good (L ∪ copySet s A) := by
    refine ⟨sub.trans subset_union_left,cl.join cl',F ∪ D,
      disjoint_union_right.mpr ⟨dis,ed.mono sub rd.1⟩,res.join rd ed,?_⟩
    rw [Restricted.mul _ ap,wt,card_union_of_disjoint (ed.mono res.1 rd.1),
      Nat.cast_add,mul_add,← add_assoc,exp_add]
    exact mul_le_mul le (exp_le_exp.mpr (le_mul_of_one_le_right
      (aTri_pos ht).le (by exact_mod_cast one))) (exp_pos _).le (exp_pos _).le
  have lt : L ⊂ L ∪ copySet s A :=
    ⟨subset_union_left,fun e => out (cs.trans (subset_union_right.trans e))⟩
  exact (card_lt_card lt).not_ge (best _ (mem_filter.mpr ⟨mem_univ _,good⟩))

end IsingGraphCovers.Tetrahedron.Diamond
