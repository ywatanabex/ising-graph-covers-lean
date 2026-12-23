module
public import IsingGraphCovers.Paper04.Stars

/-! Keeping the exact even-subgraph sum on a prescribed edge set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Restricted
open Real CycleLift Circuit Finset
open scoped Classical

variable {V E : Type} [DecidableEq E] [DecidableEq V] (G : Graph V E)

def vertices (A : Finset E) := A.image G.src ∪ A.image G.dst
def evenSets (A : Finset E) := A.powerset.filter (IsEven G)
def part (A : Finset E) (t : ℝ) := ∑ B ∈ evenSets G A, t ^ B.card

omit [DecidableEq E] in
theorem mem {A B : Finset E} : B ∈ evenSets G A ↔ B ⊆ A ∧ IsEven G B := by
  simp [evenSets]

omit [DecidableEq E] in
theorem empty (t : ℝ) : part G ∅ t = 1 := by
  have h : evenSets G ∅ = {∅} := by
    ext B
    rw [mem,mem_singleton,subset_empty]
    exact ⟨And.left,fun e => ⟨e,by simp [e,IsEven,degree]⟩⟩
  simp [part,h]

omit [DecidableEq E] in
theorem positive (A : Finset E) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ part G A t :=
  sum_nonneg fun _ _ => by positivity

omit [DecidableEq E] in
theorem vmono {A B : Finset E} (sub : A ⊆ B) : vertices G A ⊆ vertices G B :=
  union_subset_union (image_subset_image sub) (image_subset_image sub)

theorem vUnion (A B : Finset E) : vertices G (A ∪ B) = vertices G A ∪ vertices G B := by
  simp only [vertices,image_union]
  exact union_union_union_comm ..

omit [DecidableEq E] in
theorem edges_disjoint {A B : Finset E} (dis : Disjoint (vertices G A) (vertices G B)) :
    Disjoint A B := disjoint_left.mpr fun _ ha hb =>
  disjoint_left.mp dis (mem_union_left _ (mem_image_of_mem G.src ha))
    (mem_union_left _ (mem_image_of_mem G.src hb))

omit [DecidableEq E] in
private theorem deg_zero {A : Finset E} {v : V} (h : v ∉ vertices G A) :
    degree G A v = 0 := by
  have a : A.filter (fun e => G.src e = v) = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
    h (mem_union_left _ (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
  have b : A.filter (fun e => G.dst e = v) = ∅ := eq_empty_iff_forall_notMem.mpr fun e he =>
    h (mem_union_right _ (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩))
  simp [degree,a,b]

private theorem deg_add {A B : Finset E} (dis : Disjoint A B) (v : V) :
    degree G (A ∪ B) v = degree G A v + degree G B v := by
  simp only [degree,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ _) (filter_subset _ _) dis)]
  omega

theorem even_union {A B : Finset E} (dis : Disjoint (vertices G A) (vertices G B)) :
    IsEven G (A ∪ B) ↔ IsEven G A ∧ IsEven G B := by
  have d := deg_add G (edges_disjoint G dis)
  constructor
  · intro h
    have both (v) : Even (degree G A v) ∧ Even (degree G B v) := by
      have eq := h v
      rw [d] at eq
      by_cases hv : v ∈ vertices G A
      · have z := deg_zero G (disjoint_left.mp dis hv)
        simp [z] at eq ⊢
        exact eq
      have z := deg_zero G hv
      simp [z] at eq ⊢
      exact eq
    exact ⟨fun v => (both v).1,fun v => (both v).2⟩
  rintro ⟨ha,hb⟩ v
  rw [d]
  exact (ha v).add (hb v)

theorem mul {A B : Finset E} (dis : Disjoint (vertices G A) (vertices G B)) (t : ℝ) :
    part G (A ∪ B) t = part G A t * part G B t := by
  let f := fun S : Finset E => (S ∩ A,S ∩ B)
  have split (S : Finset E) (h : S ⊆ A ∪ B) : S ∩ A ∪ S ∩ B = S := by
    rw [← inter_union_distrib_left,inter_eq_left.mpr h]
  have apart (S : Finset E) : Disjoint (vertices G (S ∩ A)) (vertices G (S ∩ B)) :=
    Disjoint.mono (vmono G inter_subset_right) (vmono G inter_subset_right) dis
  unfold part
  rw [sum_mul_sum,← sum_product']
  apply sum_bij' (fun S _ => f S) (fun p _ => p.1 ∪ p.2)
  · intro S hs
    obtain ⟨sub,ev⟩ := (mem G).mp hs
    rw [← split S sub,even_union G (apart S)] at ev
    exact mem_product.mpr ⟨(mem G).mpr ⟨inter_subset_right,ev.1⟩,(mem G).mpr ⟨inter_subset_right,ev.2⟩⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨sa,ea⟩ := (mem G).mp ha
    obtain ⟨sb,eb⟩ := (mem G).mp hb
    exact (mem G).mpr ⟨union_subset_union sa sb,
      (even_union G (Disjoint.mono (vmono G sa) (vmono G sb) dis)).mpr ⟨ea,eb⟩⟩
  · exact fun S hs => split S ((mem G).mp hs).1
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have sa : a ⊆ A := ((mem G).mp ha).1
    have sb : b ⊆ B := ((mem G).mp hb).1
    have d := edges_disjoint G dis
    dsimp [f]
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr sa,
      inter_eq_left.mpr sb,disjoint_iff_inter_eq_empty.mp (d.mono_left sa),
      disjoint_iff_inter_eq_empty.mp (d.symm.mono_left sb),union_empty,empty_union]
  · intro S hs
    have eq := card_union_of_disjoint (edges_disjoint G (apart S))
    rw [split S ((mem G).mp hs).1] at eq
    simp only [f,eq,pow_add]

variable [Fintype E]
omit [DecidableEq E] in
theorem lower (A : Finset E) {t : ℝ} (ht : 0 ≤ t) : part G A t ≤ gas G t := by
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter_univ _).mpr ((mem G).mp h).2)
    (fun _ _ _ => by positivity)

def outside (A : Finset E) := (circuits G).filter fun C => ¬ C ⊆ A

private theorem extract (A F : Finset E) (ev : IsEven G F) :
    ∃ p ∈ evenSets G A ×ˢ (outside G A).powerset,
      p.1 ∪ p.2.biUnion id = F ∧ p.1.card + ∑ C ∈ p.2, C.card = F.card := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases sub : F ⊆ A
    · exact ⟨(F,∅),mem_product.mpr ⟨(mem G).mpr ⟨sub,ev⟩,by simp⟩,by simp⟩
    obtain ⟨x,hx,ha⟩ := Finset.not_subset.mp sub
    obtain ⟨U,hu,eq,_⟩ := decompose G F ev
    rw [← eq] at hx
    obtain ⟨C,hc,xc⟩ := mem_biUnion.mp hx
    have cf : C ⊆ F := fun a h => eq ▸ mem_biUnion.mpr ⟨C,hc,h⟩
    have ce := (mem_filter.mp (hu hc)).2.2.1
    have diff : IsEven G (F \ C) := by
      intro v
      have h := ev v
      have d := deg_add G (disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2) : Disjoint (F \ C) C) v
      rw [sdiff_union_of_subset cf] at d
      rw [d,Nat.even_add] at h
      exact h.mpr (ce v)
    obtain ⟨⟨B,P⟩,hp,hf,hd⟩ := ih (F \ C) ⟨sdiff_subset,fun h =>
      (mem_sdiff.mp (h (cf xc))).2 xc⟩ diff
    dsimp only at hf hd
    have no : C ∉ P := fun h => by
      have q : x ∈ B ∪ P.biUnion id := mem_union_right _ (mem_biUnion.mpr ⟨C,h,xc⟩)
      rw [hf] at q
      exact (mem_sdiff.mp q).2 xc
    refine ⟨(B,insert C P),mem_product.mpr ⟨(mem_product.mp hp).1,mem_powerset.mpr
      (insert_subset (mem_filter.mpr ⟨hu hc,fun h => ha (h xc)⟩)
        (mem_powerset.mp (mem_product.mp hp).2))⟩,?_,?_⟩
    · dsimp only
      rw [biUnion_insert,id_eq,union_left_comm, hf,union_sdiff_of_subset cf]
    · dsimp only
      rw [sum_insert no]
      have := card_sdiff_add_card_eq_card cf
      omega

theorem upper (A : Finset E) {t : ℝ} (ht : 0 ≤ t) :
    gas G t ≤ part G A t * exp (∑ C ∈ outside G A, t^C.card) := by
  choose! p hp hu hs using extract G A
  let f := fun q : Finset E × Finset (Finset E) => t^q.1.card * ∏ C ∈ q.2, t^C.card
  refine le_trans (b := ∑ q ∈ evenSets G A ×ˢ (outside G A).powerset, f q) ?_ ?_
  · refine sum_le_sum_of_injOn p ?_ ?_ ?_ (fun q _ _ => by unfold f; positivity)
    · intro B hb D hd he
      rw [← hu B (mem_filter.mp hb).2,he,hu D (mem_filter.mp hd).2]
    · intro q hq
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
      exact hp B (mem_filter.mp hB).2
    intro B hb
    simp only [f,prod_pow_eq_pow_sum,← pow_add,hs B (mem_filter.mp hb).2,le_refl]
  simp only [f,sum_product,← mul_sum,← sum_mul,← prod_one_add,part,exp_sum]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => by positivity)
  gcongr with C
  simpa only [add_comm] using add_one_le_exp (t^C.card)

end IsingGraphCovers.Restricted
