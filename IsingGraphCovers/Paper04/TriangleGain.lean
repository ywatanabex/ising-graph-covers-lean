module
public import IsingGraphCovers.Paper04.TriangleFibres

/-! One face at a time, all extra triangles are disjoint from each other and the sheets. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Circuit Restricted Finset
variable {m : ℕ} {w : Wiring E m} {A : Edges} {J : ℝ}

private theorem disjoint_union {ι : Type} (s : Finset ι) (a : ι → SetOf m) (B : SetOf m)
    (h : ∀ i ∈ s, Apart w B (a i)) : Apart w B (s.biUnion a) := by
  induction s using Finset.induction_on with
  | empty => simp [Apart,vertices]
  | @insert i s _ ih =>
    rw [Apart,biUnion_insert,vUnion,disjoint_union_right]
    exact ⟨h i (mem_insert_self ..),ih (fun k hk => h k (mem_insert_of_mem hk))⟩

private theorem cross (ha : A ∈ faces) {C : SetOf m}
    (hc : C ∈ fibre w A \ onSheets w A) (s : base.Sections w) :
    Apart w C (copySet s.val univ) := by
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
  obtain ⟨u,fu,rfl⟩ := fibre_copy hc
  by_contra no
  obtain ⟨k,v,hv,e⟩ := contact fu (full_fit s univ) no
  have p : compatible A A (agree u s.val) := by
    intro i hi
    exact k i (mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_univ _⟩)
  have l := (merge_test _ ha _ ha _ p
    ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp hv).1⟩,e⟩).1
  exact hn (mem_image.mpr ⟨s,mem_univ _,
    (copy_congr fun i hi => (mem_filter.mp (l (mem_inter.mpr ⟨hi,hi⟩))).2).symm⟩)

private theorem face_gain (H : Law J) (ht : 0 < tanh J) (ha : A ∈ faces) (w : Wiring E m) :
    aTri (tanh J) * ((fibre w A).card - (base.sheetCount w:ℝ)) ≤
      base.gain (couplings J) 0 (P J) w - gain J * base.sheetCount w := by
  let s := fibre w A \ onSheets w A
  let f := fun u : base.Sections w => copySet u.val univ
  let G := base.lift w
  have a : part G (s.biUnion id) (tanh J) = exp (s.card * aTri (tanh J)) := by
    apply pack
    · exact fun _ hi _ hj => face_disjoint ha (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
    intro C hc
    obtain ⟨u,h,rfl⟩ := fibre_copy (mem_sdiff.mp hc).1
    rw [id_eq,h.part,polynomial (mem_union_left _ ha),marks,ite_eq_left ha,aTri,exp_log (by positivity)]
    norm_num
  have b : part G (univ.biUnion f) (tanh J) = exp (base.sheetCount w * gain J) := by
    rw [Graph.sheetCount,← Finset.card_univ]
    apply pack
    · intro i _ j _ ne
      by_contra no
      obtain ⟨_,v,_,e⟩ := contact (full_fit i univ) (full_fit j univ) no
      exact ne (agree_full i j ⟨v,e⟩)
    intro i _
    have eq : part base univ (tanh J) = Circuit.gas base (tanh J) := by
      unfold part Circuit.gas
      congr 1
    unfold f
    rw [(full_fit i univ).part,eq,gas_exact,gain,aK4,exp_log (by positivity)]
  have dis : Apart w (univ.biUnion f) (s.biUnion id) := by
    apply disjoint_union
    intro i hi
    exact Disjoint.symm (disjoint_union _ f i fun u _ => cross ha hi u)
  have h := Restricted.lower G (univ.biUnion f ∪ s.biUnion id) ht.le
  rw [Restricted.mul _ dis,b,a,← exp_add,H.gas,exp_le_exp] at h
  obtain ⟨sub,k⟩ := sheet_face ha w
  have d : (s.card:ℝ) = (fibre w A).card - (base.sheetCount w:ℝ) := by
    rw [show s = _ from rfl,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),k]
  rw [d] at h
  linarith

theorem Law.triangle_bounds (H : Law J) (ht : 0 < tanh J) (w : Wiring E m) :
    4*base.sheetCount w ≤ triangleCount w ∧
    aTri (tanh J) * ((triangleCount w:ℝ) - 4*base.sheetCount w) ≤
      4*(base.gain (couplings J) 0 (P J) w - gain J * base.sheetCount w) := by
  have card : faces.card = 4 := by decide
  rw [by_face]
  constructor
  · simpa [card] using sum_le_sum (s := faces) (f := fun _ => base.sheetCount w)
      (g := fun A => (fibre w A).card) (fun A h => by
        obtain ⟨s,e⟩ := sheet_face h w
        exact e ▸ card_le_card s)
  have a := sum_le_sum (s := faces) (fun i hi => face_gain H ht hi w)
  rw [← mul_sum,sum_sub_distrib,sum_const,sum_const,card] at a
  simpa only [Nat.cast_sum,nsmul_eq_mul,Nat.cast_ofNat] using a

end IsingGraphCovers.Tetrahedron
