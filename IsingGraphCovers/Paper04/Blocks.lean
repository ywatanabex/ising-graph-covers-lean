module
public import IsingGraphCovers.Paper04.Patterns

/-! Build the triangle union by adjoining isolated triangles or diamonds.
A piece is closed if every other triangle avoids all of its vertices. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Circuit Restricted Finset Hidden CycleLift Real
open scoped Classical
variable {m : ℕ} {w : Wiring E m} {s u : V → Fin m} {A B : Edges}

def agree (s u : V → Fin m) := univ.filter fun v => s v = u v
def Apart (w : Wiring E m) (L R : SetOf m) :=
  Disjoint (vertices (base.lift w) L) (vertices (base.lift w) R)
def Closed (w : Wiring E m) (L : SetOf m) :=
  ∀ C ∈ shortest (base.lift w) 3, C ⊆ L ∨ Apart w L C

theorem contact (ha : Fits w s A) (hb : Fits w u B)
    (h : ¬ Apart w (copySet s A) (copySet u B)) :
    compatible A B (agree s u) ∧
      ∃ v ∈ vertices base A ∩ vertices base B, v ∈ agree s u := by
  constructor
  · intro e he
    obtain ⟨ea,eb⟩ := mem_inter.mp he
    simp only [agree,mem_filter,mem_univ,true_and,← ha _ ea,← hb _ eb,Equiv.apply_eq_iff_eq]
  unfold Apart at h
  rw [ha.vertices,hb.vertices] at h
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨z,hz,h⟩ := mem_image.mp hy
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  exact ⟨z,mem_inter.mpr ⟨hv,hz⟩,mem_filter.mpr ⟨mem_univ _,he.symm⟩⟩

theorem copy_congr (h : ∀ v ∈ vertices base A, s v = u v) :
    copySet s A = copySet u A :=
  image_congr fun _ he => Prod.ext rfl (h _ (mem_union_left _ (mem_image_of_mem base.src he)))

theorem Fits.congr (ha : Fits w s A) (h : ∀ v ∈ Restricted.vertices base A, s v = u v) :
    Fits w u A := by
  intro e he
  rw [← h _ (mem_union_left _ (mem_image_of_mem base.src he)),
      ← h _ (mem_union_right _ (mem_image_of_mem base.dst he)),ha e he]

theorem sealed (hn : ¬ base.HasSheet w) (ha : Fits w s A) (da : A ∈ diamonds) :
    Closed w (copySet s A) := by
  intro C hc
  obtain ⟨u,B,fb,hb,rfl⟩ := representation hc
  refine or_iff_not_imp_right.mpr fun h => ?_
  obtain ⟨com,ne⟩ := contact ha hb h
  obtain ⟨sub,alt⟩ := seal_test _ da _ fb _ com ne
  have eq (v) (hv : v ∈ vertices base B) : u v = s v := (mem_filter.mp (sub hv)).2.symm
  rw [copy_congr eq]
  rcases alt with e|e
  · exact copy_sub _ e
  exfalso
  refine hn ⟨s,fun d => ?_⟩
  rcases mem_union.mp (show d ∈ A ∪ B by rw [e]; exact mem_univ _) with hd|hd
  · exact ha d hd
  exact hb.congr eq d hd

theorem merge (ha : Fits w s A) (hb : Fits w u B) (fa : A ∈ faces) (fb : B ∈ faces)
    (ns : ¬ copySet u B ⊆ copySet s A) (touch : ¬ Apart w (copySet s A) (copySet u B)) :
    ∃ v, Fits w v (A ∪ B) ∧ A ∪ B ∈ diamonds ∧
      copySet v (A ∪ B) = copySet s A ∪ copySet u B := by
  obtain ⟨com,ne⟩ := contact ha hb touch
  obtain ⟨sub,alt⟩ := merge_test _ fa _ fb _ com ne
  let v := fun z => if z ∈ vertices base A then s z else u z
  have a (z) (hz : z ∈ vertices base A) : s z = v z := by simp [v,hz]
  have b (z) (hz : z ∈ vertices base B) : u z = v z := by
    by_cases he : z ∈ vertices base A
    · exact ((mem_filter.mp (sub (mem_inter.mpr ⟨he,hz⟩))).2.symm.trans (a z he))
    simp [v,he]
  refine ⟨v,?_,?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h|h
    · exact ha.congr a _ h
    exact hb.congr b _ h
  · rcases alt with rfl|h
    · exact (ns (by rw [copy_congr a,copy_congr b])).elim
    exact h
  rw [copy_congr a,copy_congr b,copySet,image_union]
  rfl

def Reserved (w : Wiring E m) (L F : SetOf m) :=
  F ⊆ L ∧ ∀ a ∈ F, ∀ S : SetOf m, S ⊆ F ∪ Lᶜ →
    Route base w S 3 (base.src a.1,a.2) (base.dst a.1,w a.1 a.2)

theorem reserve_piece {t : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : Fits w s A) (pa : A ∈ pieces) :
    ∃ F, Reserved w (copySet s A) F ∧
      2 * F.card ≤ (Restricted.vertices (base.lift w) (copySet s A)).card ∧
      part (base.lift w) (copySet s A) t ≤ exp (aDia t/2 * F.card) := by
  obtain ⟨F,hf,hcard,h⟩ := mark_test _ pa
  refine ⟨copySet s F,⟨copy_sub _ hf,?_⟩,?_,?_⟩
  · intro a ha' S hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha'
    obtain ⟨D,fd,sub,ed,uniq⟩ := h e he
    have hD : D ∈ shortest base 3 := triangles.symm ▸ fd
    have ev := (ha.sub sub).even.mpr (mem_filter.mp (mem_filter.mp hD).1).2.2.1
    have c : (copySet s D).card = 3 := by
      rw [copySet,card_image_of_injective _ (copy_inj s),(mem_filter.mp hD).2]
    have ne := card_pos.mp (show 0 < (copySet s D).card by omega)
    have circ : IsCircuit (base.lift w) (copySet s D) := by
      refine ⟨ne,ev,fun R hR hne hev => ?_⟩
      obtain ⟨U,hu,eq,_⟩ := decompose _ _ hev
      obtain ⟨a,hx⟩ := hne
      rw [← eq] at hx
      obtain ⟨C,hc,_⟩ := mem_biUnion.mp hx
      have cr : C ⊆ R := fun a h => eq ▸ mem_biUnion.mpr ⟨C,hc,h⟩
      exact (eq_of_subset_of_card_le hR
        (c.le.trans ((girth.lift w (mem_filter.mp (hu hc)).2).trans (card_le_card cr)))).symm.subset
    apply (detours circ c.le).2 _ (mem_image_of_mem (copyEdge s) ed)
    intro b hb hD'
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hD'
    rcases mem_union.mp (hs hb) with hF|hN
    · obtain ⟨f,hf,eq⟩ := mem_image.mp hF
      exact congrArg _ (uniq d ((copy_inj s eq) ▸ hf) hd)
    exact (mem_compl.mp hN (mem_image_of_mem _ (sub hd))).elim
  · have count : ∀ A ∈ pieces, 2 * marks A ≤ (Restricted.vertices base A).card := by decide
    rw [ha.vertices,card_image_of_injective _ (show Function.Injective (fun v => (v,s v)) from
      fun v u e => congrArg Prod.fst e),copySet,card_image_of_injective _ (copy_inj s),hcard]
    exact count _ pa
  rw [ha.part,copySet,card_image_of_injective _ (copy_inj s),hcard]
  exact piece_cost pa ht ht'

theorem Reserved.join {L F R D : SetOf m} (a : Reserved w L F) (b : Reserved w R D) (dis : Disjoint L R) :
    Reserved w (L ∪ R) (F ∪ D) := by
  refine ⟨union_subset_union a.1 b.1,fun x hx S hs => ?_⟩
  rcases mem_union.mp hx with h|h
  · apply a.2 _ h _; intro e he
    have h1 : e ∈ D → e ∉ L := fun d => disjoint_left.mp dis.symm (b.1 d)
    have := hs he
    simp at this ⊢
    tauto
  apply b.2 _ h _; intro e he
  have h1 : e ∈ F → e ∉ R := fun f => disjoint_left.mp dis (a.1 f)
  have := hs he
  simp at this ⊢
  tauto

end IsingGraphCovers.Tetrahedron
