module
public import IsingGraphCovers.Paper04.Blocks

/-! A cut certificate with cost exactly half the diamond weight per
reserved input. The number of sheets and the wiring are arbitrary. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Circuit Restricted Finset Hidden Real
open scoped Classical
variable {m : ℕ} {w : Wiring E m} {L R : SetOf m} {t : ℝ}

theorem Closed.join (a : Closed w L) (b : Closed w R) : Closed w (L ∪ R) := by
  intro C hc
  rcases a C hc with h|h
  · exact .inl (h.trans subset_union_left)
  rcases b C hc with k|k
  · exact .inl (k.trans subset_union_right)
  right
  rw [Apart,vUnion,disjoint_union_left]
  exact ⟨h,k⟩

theorem add_piece (hn : ¬ base.HasSheet w) (cl : Closed w L)
    {C : SetOf m} (hc : C ∈ shortest (base.lift w) 3) (out : ¬ C ⊆ L) :
    ∃ s A, Fits w s A ∧ A ∈ pieces ∧ Closed w (copySet s A) ∧
      Apart w L (copySet s A) ∧ C ⊆ copySet s A := by
  have dis := (cl C hc).resolve_left out
  obtain ⟨s,A,fa,ha,rfl⟩ := representation hc
  by_cases h : Closed w (copySet s A)
  · exact ⟨s,A,ha,mem_union_left _ fa,h,dis,Finset.Subset.refl _⟩
  unfold Closed at h
  push Not at h
  obtain ⟨D,hd,ns,touch⟩ := h
  have d : Apart w L D := (cl _ hd).resolve_left (fun sub =>
    touch (Disjoint.mono_right (vmono _ sub) (Disjoint.symm dis)))
  obtain ⟨u,B,fb,hb,rfl⟩ := representation hd
  obtain ⟨v,hv,dia,eq⟩ := merge ha hb fa fb ns touch
  refine ⟨v,_,hv,mem_union_right _ dia,sealed hn hv dia,?_,by rw [eq]; exact subset_union_left⟩
  rw [Apart,eq,vUnion,disjoint_union_right]
  exact ⟨dis,d⟩

theorem certificate (hn : ¬ base.HasSheet w) (ht : 0 < t) (ht' : t < 1) :
    ∃ L F, (∀ C ∈ shortest (base.lift w) 3, C ⊆ L) ∧ Reserved w L F ∧
      2 * F.card ≤ (vertices (base.lift w) L).card ∧
      part (base.lift w) L t ≤ exp (aDia t/2 * F.card) := by
  let H := base.lift w
  let Good := fun L => Closed w L ∧ ∃ F, Reserved w L F ∧
      2 * F.card ≤ (vertices H L).card ∧
      part H L t ≤ exp (aDia t/2 * F.card)
  have ne : (univ.filter Good).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_,∅,?_,?_⟩⟩
    · exact fun _ _ => .inr (by simp [Apart,vertices])
    · simp [Reserved]
    simp [Restricted.empty]
  obtain ⟨L,hL,best⟩ := exists_max_image _ Finset.card ne
  obtain ⟨cl,F,f,size,le⟩ := (mem_filter.mp hL).2
  refine ⟨L,F,?_,f,size,le⟩
  intro C hc
  by_contra no
  obtain ⟨s,A,fit,pa,cl',dis,sub⟩ := add_piece hn cl hc no
  obtain ⟨D,d,sz,le'⟩ := reserve_piece ht ht' fit pa
  have ed := edges_disjoint _ dis
  have good : Good (L ∪ copySet s A) := by
    refine ⟨cl.join cl',F ∪ D,f.join d ed,?_,?_⟩
    · rw [card_union_of_disjoint (ed.mono f.1 d.1),vUnion,card_union_of_disjoint dis]
      rw [mul_add]
      exact Nat.add_le_add size sz
    rw [Restricted.mul _ dis,card_union_of_disjoint (ed.mono f.1 d.1),
      Nat.cast_add,mul_add,exp_add]
    exact mul_le_mul le le' (positive _ _ ht.le) (exp_pos _).le
  have lt : L ⊂ L ∪ copySet s A :=
    ⟨subset_union_left,fun e => no (sub.trans (subset_union_right.trans e))⟩
  exact (card_lt_card lt).not_ge (best _ (mem_filter.mpr ⟨mem_univ _,good⟩))

theorem bound (hn : ¬ base.HasSheet w) (ht : 0 < t) (ht' : t < 1)
    (half : alphabet E*t ≤ 1/2) (small : 2*(alphabet E*t)^4 ≤ aDia t/2)
    {R : ℕ} (hr : 1 ≤ R) :
    gas (base.lift w) t ≤ exp (aDia t/2 * capacity base w (R*3) +
      Fintype.card E * (m:ℝ) * (2*(alphabet E*t)^(R+1))) := by
  obtain ⟨A,F,cover,res,_,cost⟩ := certificate hn ht ht'
  let H := base.lift w
  let M := (outside H A).filter fun C => C.card ≤ R
  let B := (outside H A).filter fun C => ¬ C.card ≤ R
  have Mprop (C) (hc : C ∈ M) : IsCircuit H C ∧ 4 ≤ C.card := by
    obtain ⟨h,no⟩ := mem_filter.mp (mem_filter.mp hc).1
    have c := (mem_filter.mp h).2
    exact ⟨c,lt_of_le_of_ne (girth.lift w c) (fun e => no (cover _ (mem_filter.mpr ⟨h,e.symm⟩)))⟩
  obtain ⟨D,hit,bd⟩ := split_cuts (w := w) (by decide : 1 ≤ 3) hr res.1
    (fun a ha => res.2 _ ha _ (Finset.Subset.refl _)) M (by
      intro C hc
      exact ⟨detours (Mprop _ hc).1 (mem_filter.mp hc).2,(mem_filter.mp (mem_filter.mp hc).1).2⟩)
  have bprop (C) (hc : C ∈ B) : IsCircuit H C ∧ R+1 ≤ C.card :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1).2,lt_of_not_ge (mem_filter.mp hc).2⟩
  have hits : Hits univ B := by
    intro C hC
    obtain ⟨a,ha⟩ := (bprop _ hC).1.1
    exact ⟨a,ha,mem_univ _⟩
  refine (Restricted.upper H A ht.le).trans
    ((mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans ?_)
  rw [← exp_add,← sum_filter_add_sum_filter_not (outside H A) (fun C => C.card ≤ R),← add_assoc]
  apply exp_le_exp.mpr
  apply add_le_add
  · have c : (F.card:ℝ) + D.card ≤ capacity base w (R*3) := by exact_mod_cast bd
    have h := (tail M _ ht.le half Mprop hit).trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))
    linarith [mul_le_mul_of_nonneg_left c (half_pos (aDia_pos ht)).le]
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using tail B _ ht.le half bprop hits

end IsingGraphCovers.Tetrahedron
