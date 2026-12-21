module
public import IsingGraphCovers.Paper01.ResidualCriterion

/-! Combining fixed chords and disjoint short cycles. Each hidden output has a
single detour in the graph with *all* the chosen edges removed. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set
open scoped Topology Classical

open Finset
variable {V E : Type} {m R r : ℕ} {G : Graph V E} {w : Wiring E m}
    {S F A : Inputs E m} {x y z : V × Fin m}

theorem Route.join (p : Route G w S R x y) (q : Route G w S r y z) :
    Route G w S (R+r) x z := by
  induction p with
  | stay => exact q.mono (by omega)
  | fwd hi _ ih => rw [Nat.succ_add]; exact .fwd hi (ih q)
  | bwd hi _ ih => rw [Nat.succ_add]; exact .bwd hi (ih q)

theorem Route.rev (p : Route G w S R x y) : Route G w S R y x := by
  induction p with
  | stay => exact .stay
  | fwd hi _ ih => exact ih.join (.bwd hi .stay)
  | bwd hi _ ih => exact ih.join (.fwd hi .stay)

theorem Route.substitute (p : Route G w A R x y)
    (h : ∀ a : E × Fin m, a ∉ A →
      Route G w S r (G.src a.1,a.2) (G.dst a.1,w a.1 a.2)) :
    Route G w S (R*r) x y := by
  induction p with
  | stay => exact .stay
  | @fwd k x e i hi _ ih =>
    rw [Nat.succ_mul, add_comm]
    exact (h (e,i) hi).join ih
  | @bwd k x e i hi _ ih =>
    rw [Nat.succ_mul, add_comm]
    exact (h (e,i) hi).rev.join ih

/-- A maximal disjoint family meets every member. The overlap counts
include the member itself. -/
theorem pack {α : Type} [DecidableEq α] (B : Finset (Finset α)) (D : ℕ)
    (hne : ∀ C ∈ B, C.Nonempty)
    (hb : ∀ C ∈ B, (B.filter fun C' => ¬Disjoint C C').card ≤ D) :
    ∃ P ⊆ B, (P : Set (Finset α)).PairwiseDisjoint id ∧ B.card ≤ P.card*D := by
  let ok := fun P : Finset (Finset α) => (P : Set (Finset α)).PairwiseDisjoint id
  have ne : (B.powerset.filter ok).Nonempty := by
    exact ⟨∅,by simp [ok]⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image _ Finset.card ne
  obtain ⟨hs,hd⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp hs
  refine ⟨P,sub,hd,?_⟩
  let touch := fun C : Finset α => B.filter fun C' => ¬Disjoint C C'
  have cover : B ⊆ P.biUnion touch := by
    intro C hC
    by_contra he
    have hdis (a) (ha : a ∈ P) : Disjoint a C := by
      by_contra h
      exact he (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hC,h⟩⟩)
    have hnot : C ∉ P := by
      intro hh
      have h0 := disjoint_self.mp (hdis C hh)
      exact (hne C hC).ne_empty h0
    have hi : ok (insert C P) := by
      intro a ha b hb' hab
      simp only [Finset.mem_coe,Finset.mem_insert] at ha hb'
      rcases ha with rfl|ha <;> rcases hb' with rfl|hb'
      · exact (hab rfl).elim
      · exact (hdis _ hb').symm
      · exact hdis _ ha
      · exact hd ha hb' hab
    have gt := hmax (insert C P) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hC sub),hi⟩)
    rw [card_insert_of_notMem hnot] at gt
    omega
  calc
    _ ≤ (P.biUnion touch).card := card_le_card cover
    _ ≤ ∑ a ∈ P, (touch a).card := card_biUnion_le
    _ ≤ ∑ _ ∈ P, D := sum_le_sum fun a ha => hb a (sub ha)
    _ = _ := by simp

variable [Fintype E] [DecidableEq E]

/-- F consists of fixed chords. A additionally contains all tree edges.
Every chord in F has its own tree detour. B contains cycles leaving A. -/
theorem augmented {D : ℕ} {B : Finset (Inputs E m)} (hr : 1 ≤ r) (hF : F ⊆ A)
    (ht : ∀ a ∈ F, Route G w (F ∪ Aᶜ) r (G.src a.1,a.2) (G.dst a.1,w a.1 a.2))
    (hb : ∀ C ∈ B, Detours G w r C ∧ ¬ C ⊆ A)
    (hov : ∀ C ∈ B, (B.filter fun C' => ¬Disjoint C C').card ≤ D) :
    ∃ l : ℕ, B.card ≤ l * D ∧ F.card + l ≤ capacity G w (r*r) := by
  obtain ⟨P,hP,dis,bd⟩ := pack B D (fun C hC => (hb C hC).1.1) hov
  choose pick hp using fun C : ↥P => Finset.not_subset.mp (hb _ (hP C.property)).2
  have inj (a b : ↥P) (h : pick a ∈ b.val) : a = b := by
    by_contra hne
    exact disjoint_left.mp (dis a.property b.property
      (fun he => hne (Subtype.ext he))) (hp a).1 h
  let L := P.attach.image pick
  have card : L.card = P.card := by
    unfold L
    rw [card_image_of_injective _ (show Function.Injective pick from
      fun a b h => inj a b (by rw [h]; exact (hp b).1)),card_attach]
  have le : L ⊆ Aᶜ := by
    intro b h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact Finset.mem_compl.mpr (hp a).2
  have hdis : Disjoint F L := disjoint_left.mpr fun b hf hl => Finset.mem_compl.mp (le hl) (hF hf)
  have short : Short G w (r*r) (F ∪ L) := by
    have old (a) (ha : a ∈ F) := (ht a ha).weaken (union_subset_union (Finset.Subset.refl F) le)
    intro a ha
    rcases mem_union.mp ha with hf|hl
    · exact (old a hf).mono (Nat.le_mul_of_pos_right _ hr)
    obtain ⟨C,_,rfl⟩ := mem_image.mp hl
    have route := (hb C.val (hP C.property)).1.2 (pick C) (hp C).1 L (by
      intro b h1 h2
      obtain ⟨C',_,rfl⟩ := mem_image.mp h1
      rw [inj C' C h2])
    apply route.substitute
    rintro ⟨e,i⟩ hi
    by_cases h : (e,i) ∈ F
    · exact old _ h
    exact (Route.fwd (show (e,i) ∉ F ∪ L by simp [h,hi]) Route.stay :
      Route G w (F ∪ L) 1 _ _).mono hr
  refine ⟨P.card,bd,?_⟩
  simpa only [card_union_of_disjoint hdis,card] using short.le

/-- Tree-averaged data on a section-free lift. The index ranges over a
finite support of trees. The common probability that a shortest cycle is
fundamental is p. Bad cycles are counted by the last inequality. -/
def BalancedAt (G : Graph V E) (w : Wiring E m) (g D : ℕ) (p η : ℝ)
    (B : Finset (Inputs E m)) : Prop :=
  (∀ C ∈ B, Detours G w g C) ∧
  (∀ C ∈ B, (B.filter fun C' => ¬Disjoint C C').card ≤ D) ∧
  ∃ (I : Type) (T : Finset I) (a : I → ℝ) (f s : I → Inputs E m),
    (∑ i ∈ T, a i) = 1 ∧ (∀ i ∈ T, 0 ≤ a i) ∧
    (∀ i ∈ T, f i ⊆ s i ∧
      ∀ b ∈ f i, Route G w (f i ∪ (s i)ᶜ) g (G.src b.1,b.2) (G.dst b.1,w b.1 b.2)) ∧
    (∑ i ∈ T, a i * (f i).card) = p * B.card ∧
    η * B.card ≤ ∑ i ∈ T, a i * (B.filter fun C => ¬C ⊆ s i).card

theorem BalancedAt.bound {g D : ℕ} {p η : ℝ} {B : Finset (Inputs E m)}
    (data : BalancedAt G w g D p η B) (hg : 1 ≤ g) (hD : 0 < D) :
    (p + η / D) * B.card ≤ (capacity G w (g*g) : ℝ) := by
  classical
  obtain ⟨det,ov,I,T,a,f,s,total,nn,route,avg,prop⟩ := data
  let u (i : I) := (B.filter fun C => ¬C ⊆ s i).card
  have hp : 0 < (D:ℝ) := by positivity
  have each (i : I) (hi : i ∈ T) :
      (f i).card * (D:ℝ) + u i ≤ (capacity G w (g*g):ℝ)*D := by
    obtain ⟨l,h1,h2⟩ := augmented (D := D) (B := B.filter fun C => ¬C ⊆ s i)
      hg (route i hi).1 (route i hi).2
      (fun C hC => ⟨det _ (mem_filter.mp hC).1,(mem_filter.mp hC).2⟩)
      (fun C hC => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (ov C (mem_filter.mp hC).1))
    have hu : u i ≤ l*D := h1
    exact_mod_cast (show (f i).card * D + u i ≤ capacity G w (g*g)*D from
      (Nat.add_le_add_left hu _).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right D h2))
  have comb := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (each i hi) (nn i hi))
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,total,one_mul,avg] at comb
  change η * B.card ≤ ∑ i ∈ T, a i * u i at prop
  rw [add_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ hp]
  linarith

end IsingGraphCovers.Hidden
