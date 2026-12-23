module
public import IsingGraphCovers.Paper04.TiltedUpper
public import IsingGraphCovers.Paper04.InteriorBound

/-! A catalogue of lifted triangles and diamonds. Labels at unused vertices are erased. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ} [NeZero m] {w : Wiring E m} {t : ℝ}
abbrev Item (m : ℕ) := Edges × (V → Fin m)

def entry (A : Edges) (f : ↥(vertices base A) → Fin m) : Item m :=
  (A,fun v => if h : v ∈ vertices base A then f ⟨v,h⟩ else 0)

def catalogue (m : ℕ) [NeZero m] : Finset (Item m) :=
  pieces.biUnion fun A => univ.image (entry A)

def inputs (p : Item m) := copySet p.2 p.1
def region (s : Finset (Item m)) := s.biUnion inputs
def fee (t : ℝ) (A : Edges) := if A ∈ faces then aTri t else aDia t
def charge (t : ℝ) (s : Finset (Item m)) := ∑ p ∈ s, fee t p.1
def permits (s : Finset (Item m)) := univ.filter fun w : Wiring E m => ∀ p ∈ s, Fits w p.2 p.1

theorem details (A : Edges) (ha : A ∈ pieces) :
    (A ∈ faces ∧ A.card = 3 ∧ (vertices base A).card = 3) ∨
    (A ∉ faces ∧ A.card = 5 ∧ (vertices base A).card = 4) := by
  revert A
  decide

theorem kind {p : Item m} (hp : p ∈ catalogue m) : p.1 ∈ pieces := by
  obtain ⟨A,ha,hp⟩ := mem_biUnion.mp hp
  obtain ⟨_,_,rfl⟩ := mem_image.mp hp
  exact ha

omit [NeZero m] in
theorem weight {A : Edges} {u : V → Fin m} (ha : A ∈ pieces)
    (fit : Fits w u A) (ht : 0 < t) :
    part (base.lift w) (copySet u A) t = exp (fee t A) := by
  rw [fit.part,polynomial ha,marks,fee]
  split
  · rw [aTri,exp_log (by positivity)]
    norm_num
  rw [Thresholds.exp_aDia ht.le]
  norm_num

def Valid (w : Wiring E m) (t : ℝ) (s : Finset (Item m)) :=
  s ⊆ catalogue m ∧ w ∈ permits s ∧ (s : Set (Item m)).PairwiseDisjoint inputs ∧
  part (base.lift w) (region s) t = exp (charge t s)

theorem witness (no : ¬base.HasSheet w) (ht : 0 < t) :
    ∃ s, Valid w t s ∧ ∀ C ∈ shortest (base.lift w) 3, C ⊆ region s := by
  let Good := fun s => Valid w t s ∧ Closed w (region s)
  have ne : (univ.filter Good).Nonempty := by
    refine ⟨∅,(mem_filter_univ _).mpr ⟨?_,fun _ _ => .inr (by simp [Apart,region,vertices])⟩⟩
    simp [Valid,region,charge,permits,Restricted.empty]
  obtain ⟨s,hs,best⟩ := exists_max_image _ (fun s => (region s).card) ne
  obtain ⟨v,cl⟩ := (mem_filter.mp hs).2
  refine ⟨s,v,?_⟩
  intro C hc
  by_contra out
  obtain ⟨u,A,f,pa,closed,apart,sub⟩ := add_piece no cl hc out
  let p : Item m := entry A (fun i => u i.val)
  have agree (i) (hi : i ∈ vertices base A) : u i = p.2 i := by simp [p,entry,hi]
  have pp : p ∈ catalogue m := mem_biUnion.mpr ⟨A,pa,mem_image_of_mem _ (mem_univ _)⟩
  have eq : copySet u A = inputs p := copy_congr agree
  have fresh : p ∉ s := fun h => out (sub.trans (eq.symm ▸ subset_biUnion_of_mem inputs h))
  have edge := edges_disjoint _ apart
  rw [eq] at closed apart edge sub
  have new : Good (insert p s) := by
    obtain ⟨cat,fit,dis,cost⟩ := v
    have r : region (insert p s) = inputs p ∪ region s := biUnion_insert
    refine ⟨⟨insert_subset pp cat,(mem_filter_univ _).mpr ?_,?_,?_⟩,r.symm ▸ closed.join cl⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact f.congr agree
      exact (mem_filter.mp fit).2 b h
    · rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show p ∉ (s : Set (Item m)) from fresh)]
      exact ⟨dis,fun q hq => edge.symm.mono_right (subset_biUnion_of_mem inputs hq)⟩
    rw [r,Restricted.mul _ (Disjoint.symm apart),cost,← eq,weight pa f ht,charge,charge,
      sum_insert fresh,exp_add]
    rfl
  have lt : region s ⊂ region (insert p s) := by
    rw [show region (insert p s) = _ from biUnion_insert]
    exact ⟨subset_union_right,fun h => out (sub.trans (subset_union_left.trans h))⟩
  exact (card_lt_card lt).not_ge (best _ ((mem_filter_univ _).mpr new))

omit [NeZero m] in
theorem low (s : Finset (Item m)) (ht : 0 < t) (hu : t < 1) :
    s.card * aTri t ≤ charge t s := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  unfold fee
  split
  · exact le_rfl
  linarith [aDia_gt_two_aTri ht hu,aTri_pos ht]

end IsingGraphCovers.Tetrahedron.Inventory
