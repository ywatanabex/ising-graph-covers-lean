module
public import IsingGraphCovers.Paper04.Packing

/-! Counting actual three-edge circuits by projection to one of the four faces. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Circuit CycleLift Restricted Finset
variable {m : ℕ} {w : Wiring E m} {A : Edges} {s u : V → Fin m}

def fibre (w : Wiring E m) (A : Edges) :=
  (shortest (base.lift w) 3).filter fun C => C.image Prod.fst = A

def triangleCount (w : Wiring E m) := (shortest (base.lift w) 3).card

theorem projection (s : V → Fin m) (A : Edges) : (copySet s A).image Prod.fst = A := by
  rw [copySet,image_image]
  exact image_id

theorem by_face (w : Wiring E m) : triangleCount w = ∑ A ∈ faces, (fibre w A).card := by
  apply card_eq_sum_card_fiberwise (f := fun C : SetOf m => C.image Prod.fst)
  intro C hc
  obtain ⟨s,A,fa,_,rfl⟩ := representation hc
  change (copySet s A).image Prod.fst ∈ faces
  rwa [projection]

theorem fibre_copy {C : SetOf m} (hc : C ∈ fibre w A) :
    ∃ s, Fits w s A ∧ C = copySet s A := by
  obtain ⟨h,e⟩ := mem_filter.mp hc
  obtain ⟨s,B,_,fit,rfl⟩ := representation h
  rw [projection] at e
  subst A
  exact ⟨s,fit,rfl⟩

theorem in_fibre (ha : A ∈ faces) (h : Fits w s A) : copySet s A ∈ fibre w A := by
  have a : A ∈ shortest base 3 := triangles.symm ▸ ha
  have ⟨b,c⟩ := mem_filter.mp a
  have ⟨ne,ev,minimal⟩ := (mem_filter.mp b).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
    ne.image _,h.even.mpr ev,?_⟩,?_⟩,projection ..⟩
  · intro C sub pos even
    let B := C.image Prod.fst
    have eq : copySet s B = C := by
      rw [copySet,show B = C.image Prod.fst from rfl,image_image]
      exact (image_congr (f := copyEdge s ∘ Prod.fst) (g := id) (fun a h' => by
        obtain ⟨e,_,rfl⟩ := mem_image.mp (sub h')
        rfl)).trans image_id
    have sb : B ⊆ A := (image_subset_image (f := Prod.fst) sub).trans (projection s A).subset
    have eb := (h.sub sb).even.mp (eq.symm ▸ even)
    exact (copy_sub s (minimal B sb (pos.image _) eb)).trans eq.subset
  rw [copySet,card_image_of_injective _ (copy_inj s),c]

theorem face_disjoint (ha : A ∈ faces) {C D : SetOf m}
    (hc : C ∈ fibre w A) (hd : D ∈ fibre w A) (ne : C ≠ D) : Apart w C D := by
  obtain ⟨s,h,rfl⟩ := fibre_copy hc
  obtain ⟨u,k,rfl⟩ := fibre_copy hd
  by_contra no
  obtain ⟨e,f⟩ := contact h k no
  have a := (merge_test _ ha _ ha _ e f).1
  exact ne (copy_congr fun v hv => (mem_filter.mp (a (mem_inter.mpr ⟨hv,hv⟩))).2)

theorem full_fit (s : base.Sections w) (A : Edges) : Fits w s.val A :=
  fun i _ => s.property i

theorem agree_full (s u : base.Sections w) (h : (agree s.val u.val).Nonempty) : s = u := by
  have test : ∀ S : Finset V, compatible univ univ S → S.Nonempty → S = univ := by
    unfold compatible
    decide
  have e : compatible univ univ (agree s.val u.val) := by
    intro i _
    simp only [agree,mem_filter,mem_univ,true_and,← s.property,← u.property,Equiv.apply_eq_iff_eq]
  exact Subtype.ext (funext fun v => (mem_filter.mp (show v ∈ agree s.val u.val by
    rw [test _ e h]; exact mem_univ _)).2)

def onSheets (w : Wiring E m) (A : Edges) :=
  univ.image fun s : base.Sections w => copySet s.val A

theorem sheet_face (ha : A ∈ faces) (w : Wiring E m) :
    onSheets w A ⊆ fibre w A ∧ (onSheets w A).card = base.sheetCount w := by
  constructor
  · intro C hc
    obtain ⟨s,_,rfl⟩ := mem_image.mp hc
    exact in_fibre ha (full_fit s A)
  rw [onSheets,card_image_of_injective,card_univ,Graph.sheetCount]
  intro s u h
  change copySet s.val A = copySet u.val A at h
  obtain ⟨i,hi⟩ := (mem_filter.mp (mem_filter.mp
    (show A ∈ shortest base 3 from triangles.symm ▸ ha)).1).2.1
  obtain ⟨k,_,e⟩ := mem_image.mp
    (show copyEdge s.val i ∈ copySet u.val A by rw [← h]; exact mem_image_of_mem _ hi)
  obtain ⟨rfl,eq⟩ := Prod.mk.inj e
  exact agree_full s u ⟨_,mem_filter.mpr ⟨mem_univ _,eq.symm⟩⟩

end IsingGraphCovers.Tetrahedron
