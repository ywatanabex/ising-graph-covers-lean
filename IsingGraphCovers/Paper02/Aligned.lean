module
public import IsingGraphCovers.Paper01.TreeBalance
public import IsingGraphCovers.Paper01.OneSheet

/-! A circuit whose edges all preserve tree labels lies on a single
label and projects to a circuit, not just an even set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Hidden CycleLift Finset
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {m : ℕ} {w : Wiring E m}
    {l : V → Equiv.Perm (Fin m)} {C : Inputs E m}

private theorem const_label (h : IsCircuit (G.lift w) C)
    (eq : ∀ a ∈ C, l (G.src a.1) a.2 = l (G.dst a.1) (w a.1 a.2)) :
    ∃ i, ∀ a ∈ C, l (G.src a.1) a.2 = i := by
  obtain ⟨b,hb⟩ := h.1
  let i := l (G.src b.1) b.2
  let D := C.filter fun a => l (G.src a.1) a.2 = i
  have ev : IsEven (G.lift w) D := by
    rintro ⟨v,j⟩
    have split (f : E × Fin m → V × Fin m)
        (hf : ∀ a ∈ C, l (G.src a.1) a.2 = l (f a).1 (f a).2) :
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

theorem single_projection (h : IsCircuit (G.lift w) C)
    (eq : ∀ a ∈ C, l (G.src a.1) a.2 = l (G.dst a.1) (w a.1 a.2)) :
    IsCircuit G (C.image Prod.fst) ∧ (C.image Prod.fst).card = C.card ∧
    ∃ i, ∀ e ∈ C.image Prod.fst, w e ((l (G.src e)).symm i) = (l (G.dst e)).symm i := by
  obtain ⟨i,hi⟩ := const_label h eq
  have hin : Set.InjOn (@Prod.fst E (Fin m)) C := by
    rintro ⟨e,j⟩ hj ⟨d,k⟩ hk (he : e = d)
    subst d
    exact Prod.ext rfl ((l (G.src e)).injective ((hi _ hj).trans (hi _ hk).symm))
  refine ⟨⟨h.1.image _,project_even C h.2.1 hin,?_⟩,card_image_of_injOn hin,i,?_⟩
  · intro S hs ne ev
    let D := C.filter (fun a => a.1 ∈ S)
    have proj : D.image Prod.fst = S := by
      apply Finset.Subset.antisymm
      · intro e he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp ha).2
      · intro e he
        obtain ⟨a,ha,rfl⟩ := mem_image.mp (hs he)
        exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,he⟩)
    have hd : D ⊆ C := filter_subset _ _
    have lift : IsEven (G.lift w) D := by
      rintro ⟨v,j⟩
      have split (f : E → V) (u : E × Fin m → Fin m)
          (hf : ∀ a ∈ D, l (f a.1) (u a) = i) :
          (D.filter (fun a => (f a.1,u a) = (v,j))).card =
            if l v j = i then (S.filter fun e => f e = v).card else 0 := by
        split
        next he =>
          rw [← proj,filter_image,card_image_of_injOn
            (hin.mono (show (↑(D.filter (fun a => f a.1 = v)) : Set (E × Fin m)) ⊆ (C : Set (E × Fin m)) from
              fun _ ha => hd (mem_filter.mp ha).1))]
          congr 1
          ext a
          simp only [mem_filter, Prod.mk.injEq]
          exact ⟨fun ha => ⟨ha.1,ha.2.1⟩,fun ha => ⟨ha.1,ha.2,
            (l v).injective (by simpa [ha.2,he] using hf a ha.1)⟩⟩
        next he =>
          apply card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          obtain ⟨ha,hfa⟩ := mem_filter.mp ha
          exact he (by simpa [(Prod.mk.inj hfa).1,(Prod.mk.inj hfa).2] using hf a ha)
      unfold degree
      erw [split G.src Prod.snd (fun a ha => hi a (hd ha)),
        split G.dst (fun a => w a.1 a.2) (fun a ha => (eq a (hd ha)).symm.trans (hi a (hd ha)))]
      split
      · exact ev v
      simp
    have dne : D.Nonempty := Finset.image_nonempty.mp (proj.symm ▸ ne)
    exact (Finset.image_subset_image (h.2.2 D hd dne lift)).trans proj.subset
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [← hi a ha, Equiv.symm_apply_apply, eq a ha,Equiv.symm_apply_apply]

variable [Fintype E] {T : Finset E} {g : ℕ}

/-- All short circuits are fundamental, and every longer base circuit
contains all chords, unless it is ruled out altogether. -/
structure Frame (G : Graph V E) (T : Finset E) (g : ℕ) : Prop where
  girth : ForestBelow G g
  forest : Forest G T
  one : ∀ A ∈ shortest G g, (A \ T).card = 1
  long : ∀ A, IsCircuit G A → A.card ≠ g → ∀ e, e ∉ T → e ∈ A
  align : ∀ (m : ℕ) (w : Wiring E m), ∃ l : V → Equiv.Perm (Fin m),
    ∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)

theorem Frame.fundamental (F : Frame G T g) (w : Wiring E m) :
    fund G w g T = shortest (G.lift w) g := by
  apply filter_eq_self.mpr
  intro C hc
  obtain ⟨hc,inj⟩ := projected F.girth hc
  have h := F.one _ hc
  rw [show C.image Prod.fst \ T = (C.image Prod.fst).filter (fun e => e ∉ T) by
    ext; simp,filter_image] at h
  rwa [card_image_of_injOn (inj.mono (fun _ h => (mem_filter.mp h).1))] at h

theorem Frame.escape (F : Frame G T g) (hn : ¬ G.HasSheet w)
    (hl : ∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i))
    (h : IsCircuit (G.lift w) C) (hg : C.card ≠ g) : ¬ C ⊆ same G w l := by
  intro he
  obtain ⟨c,card,i,hi⟩ := single_projection (l := l) h (fun a ha => (mem_filter.mp (he ha)).2)
  apply hn
  refine ⟨fun v => (l v).symm i,fun e => ?_⟩
  by_cases ht : e ∈ T
  · rw [Equiv.eq_symm_apply,← hl e ht,Equiv.apply_symm_apply]
  exact hi _ (F.long _ c (card ▸ hg) e ht)

end IsingGraphCovers.Circuit
