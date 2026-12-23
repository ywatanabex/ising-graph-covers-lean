module
public import IsingGraphCovers.Paper04.Restricted

/-! A partial section over a base edge set, its lifted vertices,
and preservation of its even-subgraph polynomial. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Circuit CycleLift Hidden Restricted Finset
open scoped Classical
abbrev V := Fin 4
abbrev E := Fin 6
abbrev Edges := Finset E
abbrev SetOf (m : ℕ) := Inputs E m
variable {m : ℕ} {w : Wiring E m} {s u : V → Fin m} {A B : Edges}

def Fits (w : Wiring E m) (s : V → Fin m) (A : Edges) :=
  ∀ e ∈ A, w e (s (base.src e)) = s (base.dst e)

def copyEdge (s : V → Fin m) (e : E) := (e,s (base.src e))
def copySet (s : V → Fin m) (A : Edges) := A.image (copyEdge s)

theorem copy_inj (s : V → Fin m) : Function.Injective (copyEdge s) :=
  fun _ _ h => congrArg Prod.fst h

theorem copy_sub (s : V → Fin m) (h : A ⊆ B) : copySet s A ⊆ copySet s B :=
  image_subset_image h

theorem Fits.sub (h : Fits w s A) (hb : B ⊆ A) : Fits w s B := fun e he => h e (hb he)

theorem Fits.vertices (h : Fits w s A) :
    Restricted.vertices (base.lift w) (copySet s A) =
      (Restricted.vertices base A).image (fun v => (v,s v)) := by
  unfold Restricted.vertices copySet
  rw [image_union,image_image,image_image,image_image,image_image]
  congr 1
  exact image_congr fun e he => Prod.ext rfl (h e he)

theorem Fits.even (h : Fits w s A) :
    IsEven (base.lift w) (copySet s A) ↔ IsEven base A := by
  have eq (v : V) (i : Fin m) :
      degree (base.lift w) (copySet s A) (v,i) =
        if s v = i then degree base A v else 0 := by
    have key (f : E → V) (g : E × Fin m → V × Fin m)
        (hg : ∀ e ∈ A, g (copyEdge s e) = (f e,s (f e))) :
        ((copySet s A).filter fun a => g a = (v,i)).card =
          if s v = i then (A.filter fun e => f e = v).card else 0 := by
      rw [copySet,filter_image,card_image_of_injective _ (copy_inj s)]
      split
      next hi =>
        congr 1
        exact filter_congr fun e he => by rw [hg _ he]; simp; intro h; rw [h,hi]
      next hi =>
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨ha,he⟩ := mem_filter.mp he
        rw [hg _ ha,Prod.mk.injEq] at he
        exact hi (he.1 ▸ he.2)
    rw [degree,key base.src _ (fun _ _ => rfl),key base.dst _ (fun e he => Prod.ext rfl (h e he))]
    split <;> simp [degree]
  constructor
  · intro ev v
    simpa [eq] using ev (v,s v)
  rintro ev ⟨v,i⟩
  rw [eq]
  split
  · exact ev v
  simp

theorem Fits.part (h : Fits w s A) (t : ℝ) :
    Restricted.part (base.lift w) (copySet s A) t = Restricted.part base A t := by
  symm
  unfold Restricted.part
  apply sum_bij (fun B _ => copySet s B)
  · intro B hb
    obtain ⟨sb,eb⟩ := (Restricted.mem _).mp hb
    exact (Restricted.mem _).mpr ⟨copy_sub _ sb,(h.sub sb).even.mpr eb⟩
  · intro B _ C _ he
    exact Finset.image_injective (copy_inj s) he
  · intro C hc
    obtain ⟨sub,ev⟩ := (Restricted.mem _).mp hc
    let B := C.image Prod.fst
    have e : copySet s B = C := by
      rw [copySet,show B = _ from rfl,image_image]
      exact (image_congr (f := copyEdge s ∘ Prod.fst) (g := id) (fun a ha => by
        obtain ⟨b,_,rfl⟩ := mem_image.mp (sub ha)
        rfl)).trans image_id
    have sb : B ⊆ A := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (sub ha)
      exact hd
    exact ⟨B,(Restricted.mem _).mpr ⟨sb,(h.sub sb).even.mp (e.symm ▸ ev)⟩,e⟩
  · intro B _
    rw [copySet,card_image_of_injective _ (copy_inj s)]

private theorem const_label {l : V → Equiv.Perm (Fin m)} {C : SetOf m}
    (h : IsCircuit (base.lift w) C)
    (eq : ∀ a ∈ C, l (base.src a.1) a.2 = l (base.dst a.1) (w a.1 a.2)) :
    ∃ i, ∀ a ∈ C, l (base.src a.1) a.2 = i := by
  obtain ⟨b,hb⟩ := h.1
  let i := l (base.src b.1) b.2
  let D := C.filter fun a => l (base.src a.1) a.2 = i
  have ev : IsEven (base.lift w) D := by
    rintro ⟨v,j⟩
    have split (f : E × Fin m → V × Fin m)
        (hf : ∀ a ∈ C, l (base.src a.1) a.2 = l (f a).1 (f a).2) :
        (D.filter (fun a => f a = (v,j))) =
          if l v j = i then C.filter (fun a => f a = (v,j)) else ∅ := by
      ext a
      by_cases ha : a ∈ C
      · by_cases he : f a = (v,j)
        · have hh := hf a ha
          rw [he] at hh
          split <;> simp_all only [D,mem_filter,Finset.notMem_empty,and_true,and_false]
        · split <;> simp [D,he]
      · split <;> simp [D,ha]
    rw [degree,split _ (fun _ _ => rfl),split _ eq]
    split
    · exact h.2.1 (v,j)
    simp
  have sub := h.2.2 D (filter_subset _ _) ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩ ev
  exact ⟨i,fun a ha => (mem_filter.mp (sub ha)).2⟩

theorem representation {C : SetOf m} (hc : C ∈ shortest (base.lift w) 3) :
    ∃ s A, A ∈ faces ∧ Fits w s A ∧ C = copySet s A := by
  obtain ⟨l,hl⟩ := gauges w
  have ha := (projected girth hc).1
  rw [triangles] at ha
  have test : ∀ A ∈ faces, ∃ T ∈ stars, (A \ T).card = 1 := by decide
  obtain ⟨T,ht,hT⟩ := test _ ha
  have h1 : (off T C).card = 1 := by
    rw [show C.image Prod.fst \ T = (C.image Prod.fst).filter (fun e => e ∉ T) by
      ext; simp,filter_image,card_image_of_injOn ((projected girth hc).2.mono
      (fun _ h => (mem_filter.mp h).1))] at hT
    exact hT
  have eq (a) (h : a ∈ C) : l T (base.src a.1) a.2 = l T (base.dst a.1) (w a.1 a.2) := by
    by_cases u : a.1 ∈ T
    · exact hl T ht _ u _
    exact (mem_filter.mp ((routes (w := w) (g := 3) (hl T ht)).1
      (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hc,h1⟩,mem_filter.mpr ⟨h,u⟩⟩))).2
  obtain ⟨i,hi⟩ := const_label (l := l T) (mem_filter.mp (mem_filter.mp hc).1).2 eq
  let s := fun v => (l T v).symm i
  have key (a) (h : a ∈ C) : s (base.src a.1) = a.2 := by
    unfold s; rw [← hi a h,Equiv.symm_apply_apply]
  refine ⟨s,_,ha,?_,?_⟩
  · intro e he
    obtain ⟨a,h,rfl⟩ := mem_image.mp he
    rw [key a h,show s (base.dst a.1) = _ from rfl,Equiv.eq_symm_apply,← eq a h,hi a h]
  · rw [copySet,image_image]
    symm
    exact (image_congr (f := copyEdge s ∘ Prod.fst) (g := id) (fun a ha => Prod.ext rfl (key a ha))).trans image_id

end IsingGraphCovers.Tetrahedron
