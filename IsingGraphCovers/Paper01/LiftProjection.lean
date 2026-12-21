module
public import IsingGraphCovers.Paper01.LiftGirth

/-! Projection of the shortest circuits and uniqueness of a fundamental
circuit above each marked chord. No assumption about a particular cover. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open CycleLift Hidden Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {m g : ℕ} {w : Wiring E m}

private theorem project_count (C : Inputs E m)
    (hi : Set.InjOn (@Prod.fst E (Fin m)) (C : Set (E × Fin m))) (f : E → V) (z : E × Fin m → Fin m) (v : V) :
    ((C.image Prod.fst).filter fun e => f e = v).card =
      ∑ i, (C.filter fun a => (f a.1,z a) = (v,i)).card := by
  rw [filter_image,Finset.card_image_of_injOn (hi.mono (show
    (↑(C.filter (fun a => f a.1 = v)) : Set (E × Fin m)) ⊆ (C : Set (E × Fin m)) from fun _ h => (mem_filter.mp h).1))]
  have h := Finset.sum_card_fiberwise_eq_card_filter (C.filter (fun a => f a.1 = v)) univ z
  simpa [filter_filter] using h.symm

theorem project_even (C : Inputs E m) (hc : IsEven (G.lift w) C)
    (hi : Set.InjOn (@Prod.fst E (Fin m)) (C : Set (E × Fin m))) : IsEven G (C.image Prod.fst) := by
  intro v
  unfold degree
  rw [project_count C hi G.src Prod.snd,project_count C hi G.dst (fun a => w a.1 a.2),
    ← sum_add_distrib]
  exact Finset.even_sum _ (fun i _ => hc (v,i))

omit [DecidableEq E] in
theorem base_girth (hg : ForestBelow G g) (A : Finset E) (hn : A.Nonempty)
    (h : IsEven G A) : g ≤ A.card := by
  by_contra! he
  obtain ⟨e,he',h1|h2⟩ := hg A hn he
  · have := h (G.src e)
    rw [leaf_src _ he' h1] at this
    simp at this
  have := h (G.dst e)
  rw [leaf_dst _ he' h2] at this
  simp at this

variable [Fintype E]

theorem projected (hg : ForestBelow G g) {C : Inputs E m} (hC : C ∈ shortest (G.lift w) g) :
    C.image Prod.fst ∈ shortest G g ∧ Set.InjOn (@Prod.fst E (Fin m)) (C : Set (E × Fin m)) := by
  obtain ⟨h,s⟩ := mem_filter.mp hC
  have h := (mem_filter.mp h).2
  have p := proj_size hg w h
  have eq : (C.image Prod.fst).card = C.card := le_antisymm card_image_le (s.symm ▸ p)
  have inj := Finset.card_image_iff.mp eq
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Finset.mem_univ _,h.1.image _,project_even C h.2.1 inj,
    ?_⟩,eq.trans s⟩,inj⟩
  intro A ha ne ev
  exact (Finset.eq_of_subset_of_card_le ha ((eq.trans s).le.trans (base_girth hg A ne ev))).symm.subset

omit [Fintype E] in
private theorem strip {A B : Finset E} (ha : IsEven G A) (hb : IsEven G B) :
    IsEven G ((A ∪ B) \ (A ∩ B)) := by
  have split (p : E → Prop) [DecidablePred p] :
      (((A ∪ B) \ (A ∩ B)).filter p).card + 2*((A.filter p) ∩ (B.filter p)).card =
        (A.filter p).card + (B.filter p).card := by
    rw [show ((A ∪ B) \ (A ∩ B)).filter p =
        (A.filter p ∪ B.filter p) \ (A.filter p ∩ B.filter p) by
      ext; simp; tauto]
    have sub : A.filter p ∩ B.filter p ⊆ A.filter p ∪ B.filter p :=
      fun _ h => mem_union_left _ (mem_inter.mp h).1
    have := card_sdiff_add_card_eq_card sub
    have := Finset.card_union_add_card_inter (A.filter p) (B.filter p)
    omega
  intro v
  have a := ha v
  have b := hb v
  unfold degree at *
  have := split (fun e => G.src e = v)
  have := split (fun e => G.dst e = v)
  rw [Nat.even_iff] at a b ⊢
  omega

theorem unique_chord (T : Finset E) (ht :
    ∀ A ⊆ T, A.Nonempty → ∃ e ∈ A, Leaf G A e (G.src e) ∨ Leaf G A e (G.dst e))
    {A B : Inputs E m} (ha : IsEven (G.lift w) A) (hb : IsEven (G.lift w) B)
    (he : A.filter (fun a => a.1 ∉ T) = B.filter (fun a => a.1 ∉ T)) : A = B := by
  let C := (A ∪ B) \ (A ∩ B)
  by_contra hn
  have hne : C.Nonempty := by
    by_contra! h
    have eq : A ∪ B ⊆ A ∩ B := Finset.sdiff_eq_empty_iff_subset.mp h
    exact hn (Finset.Subset.antisymm
      (fun _ h => (mem_inter.mp (eq (mem_union_left _ h))).2)
      (fun _ h => (mem_inter.mp (eq (mem_union_right _ h))).1))
  have sub : C.image Prod.fst ⊆ T := by
    intro e h
    obtain ⟨a,ha',rfl⟩ := mem_image.mp h
    by_contra ht'
    have hf : a ∈ A.filter (fun a => a.1 ∉ T) ↔ a ∈ B.filter (fun a => a.1 ∉ T) := by rw [he]
    simp [ht'] at hf
    obtain ⟨H1,H2⟩ := Finset.mem_sdiff.mp ha'
    rw [Finset.mem_union] at H1
    rw [Finset.mem_inter] at H2
    tauto
  obtain ⟨P,hP,hu,_⟩ := decompose (G.lift w) C (strip ha hb)
  obtain ⟨a,ha'⟩ := hne
  rw [← hu] at ha'
  obtain ⟨D,hD,hda⟩ := mem_biUnion.mp ha'
  have circ := (mem_filter.mp (hP hD)).2
  have dc : D ⊆ C := fun x hx => by rw [← hu]; exact mem_biUnion.mpr ⟨D,hD,hx⟩
  obtain ⟨e,he',leaf⟩ := ht _ ((Finset.image_subset_image dc).trans sub) (circ.1.image _)
  exact no_leaf w circ he' leaf

end IsingGraphCovers.Circuit
