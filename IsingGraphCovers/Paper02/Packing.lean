module
public import IsingGraphCovers.Paper02.FrameBound

/-! A packing of long circuits compatible with reserving one input per
shortest circuit. Two members of the packing never touch the same shortest
circuit. Greedy selection in order of length gives a uniform weight bound. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Finset Hidden CycleLift Real
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {G : Graph V E}
    {m g R : ℕ} {w : Wiring E m}

def Separated (G : Graph V E) (g : ℕ) :=
  ∀ C ∈ shortest G g, ∀ D ∈ shortest G g, ∀ a ∈ C, a ∈ D → C = D

theorem Separated.lift (h : Separated G g) (hg : ForestBelow G g)
    (w : Wiring E m) : Separated (G.lift w) g := by
  intro C hc D hd a ha hb
  obtain ⟨c,ci⟩ := projected hg hc
  obtain ⟨d,di⟩ := projected hg hd
  have eq := h _ c _ d a.1 (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  let T := (C.image Prod.fst).erase a.1
  have ht : Forest G T := by
    intro A sub ne
    apply hg A ne
    apply (card_le_card sub).trans_lt
    unfold T
    rw [← (mem_filter.mp c).2]
    exact card_erase_lt_of_mem (mem_image_of_mem _ ha)
  have off (B : Inputs E m) (inj : Set.InjOn (@Prod.fst E (Fin m)) B)
      (hB : a ∈ B) (e : B.image Prod.fst = C.image Prod.fst) :
      B.filter (fun b => b.1 ∉ T) = {a} := by
    ext b
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨u,v⟩
      apply inj u hB
      by_contra ne
      exact v (mem_erase.mpr ⟨ne,by rw [← e]; exact mem_image_of_mem _ u⟩)
    rintro rfl
    exact ⟨hB,notMem_erase _ _⟩
  exact unique_chord T ht (mem_filter.mp (mem_filter.mp hc).1).2.2.1
    (mem_filter.mp (mem_filter.mp hd).1).2.2.1 ((off C ci ha rfl).trans (off D di hb eq.symm).symm)

namespace Packing
variable {α : Type} [DecidableEq α] {S : Finset (Finset α)}

def band (S : Finset (Finset α)) (C : Finset α) :=
  C ∪ (S.filter (fun A => ¬ Disjoint C A)).biUnion id

theorem self (C : Finset α) : C ⊆ band S C := subset_union_left

theorem touch {A C : Finset α} (ha : A ∈ S) (hne : ¬Disjoint C A) :
    A ⊆ band S C := fun _ h => mem_union_right _ (mem_biUnion.mpr
      ⟨A,mem_filter.mpr ⟨ha,hne⟩,h⟩)

theorem symm {C D : Finset α} (h : Disjoint (band S C) D) : Disjoint (band S D) C := by
  apply disjoint_left.mpr
  intro a ha hc
  rcases mem_union.mp ha with hd|hb
  · exact disjoint_left.mp h (self C hc) hd
  obtain ⟨A,hA,ha'⟩ := mem_biUnion.mp hb
  obtain ⟨hs,ne⟩ := mem_filter.mp hA
  exact ne (h.symm.mono_right (touch hs (not_disjoint_iff.mpr ⟨a,hc,ha'⟩)))

theorem band_size (sep : ∀ C ∈ S, ∀ D ∈ S, ∀ a ∈ C, a ∈ D → C = D)
    (sz : ∀ C ∈ S, C.card = g) (C : Finset α) :
    (band S C).card ≤ (g+1)*C.card := by
  let B := S.filter (fun A => ¬ Disjoint C A)
  have h (A : ↥B) := not_disjoint_iff.mp (mem_filter.mp A.property).2
  choose a ha hb using h
  have le : B.card ≤ C.card := by
    have inj : Function.Injective (fun A : ↥B => (⟨a A,ha A⟩ : ↥C)) := by
      intro A D eq
      apply Subtype.ext
      exact sep _ (mem_filter.mp A.property).1 _ (mem_filter.mp D.property).1 _
        (hb A) (by rw [show a A = a D from congrArg Subtype.val eq]; exact hb D)
    simpa using Fintype.card_le_of_injective _ inj
  apply (card_union_le _ _).trans
  have eq : ∑ A ∈ B, (id A).card = B.card * g := by
    simp only [id_eq]
    rw [sum_congr (s₁ := B) rfl (g := fun _ => g) (fun A hA => sz A (mem_filter.mp hA).1),
      sum_const,smul_eq_mul]
  apply (Nat.add_le_add_left (card_biUnion_le.trans eq.le) C.card).trans
  rw [add_mul,one_mul,add_comm,mul_comm g]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right g le) _

def Compatible (S P : Finset (Finset α)) :=
  ∀ C ∈ P, ∀ D ∈ P, C ≠ D → Disjoint (band S C) D

private theorem length_cost {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2)
    {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (n:ℝ)*u^n ≤ k*u^k := by
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast hk.trans hn
    rw [Nat.cast_add_one,pow_succ,← mul_assoc,mul_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (show (n+1:ℝ)*u ≤ n by nlinarith)
      (pow_nonneg hu _)) ih

theorem greedy {t : ℝ} (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2)
    (sep : Separated (G.lift w) g) (B : Finset (Inputs E m))
    (hb : ∀ C ∈ B, IsCircuit (G.lift w) C ∧ g+1 ≤ C.card) :
    ∃ P ⊆ B, Compatible (shortest (G.lift w) g) P ∧
      ∑ C ∈ B, t^C.card ≤ P.card * (2*(g+1:ℝ)^2*(alphabet E*t)^(g+1)) := by
  let S := shortest (G.lift w) g
  let K := 2*(g+1:ℝ)^2*(alphabet E*t)^(g+1)
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases ne : B.Nonempty
    case neg =>
      exact ⟨∅,empty_subset _,by simp [Compatible],by simp [not_nonempty_iff_eq_empty.mp ne]⟩
    obtain ⟨C,hC,min⟩ := exists_min_image B Finset.card ne
    let L := B.filter (fun A => Disjoint (band S C) A)
    let N := B.filter (fun A => ¬ Disjoint (band S C) A)
    have no : C ∉ L := fun hc =>
      let ⟨a,ha⟩ := (hb C hC).1.1
      disjoint_left.mp (mem_filter.mp hc).2 (self C ha) ha
    have sub : L ⊆ B := filter_subset _ _
    obtain ⟨P,ps,co,ub⟩ := ih L ⟨sub,fun h => no (h hC)⟩ (fun _ h => hb _ (sub h))
    have up : ∑ D ∈ N, t^D.card ≤ K := by
      have k := (hb C hC).2
      have hit : Hits (band S C) N := by
        intro D hD
        obtain ⟨a,h1,h2⟩ := not_disjoint_iff.mp (mem_filter.mp hD).2
        exact ⟨a,h2,h1⟩
      have card : ((band S C).card:ℝ) ≤ (g+1:ℝ)*C.card := by
        exact_mod_cast band_size sep (fun A ha => (mem_filter.mp ha).2) C
      have hp : 0 ≤ alphabet E * t := mul_nonneg (by linarith [alphabet_ge E]) ht
      apply (tail N C.card ht ht' (fun D hD =>
        ⟨(hb _ (mem_filter.mp hD).1).1,min _ (mem_filter.mp hD).1⟩) hit).trans
      refine (mul_le_mul_of_nonneg_right card (by positivity :
        0 ≤ 2*(alphabet E*t)^C.card)).trans ?_
      have hc := length_cost hp ht' (by omega : 1 ≤ g+1) k
      rw [Nat.cast_add_one] at hc
      unfold K
      linarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2*(g+1:ℝ))]
    refine ⟨insert C P,insert_subset hC (ps.trans sub),?_,?_⟩
    · intro U hu D hd hn
      rcases mem_insert.mp hu with rfl|u <;> rcases mem_insert.mp hd with rfl|d
      · exact False.elim (hn rfl)
      · exact (mem_filter.mp (ps d)).2
      · exact symm (mem_filter.mp (ps u)).2
      exact co _ u _ d hn
    rw [← sum_filter_add_sum_filter_not B (fun D => Disjoint (band S C) D),
      card_insert_of_notMem (show C ∉ P from fun hp => no (ps hp)),Nat.cast_add_one,add_mul,one_mul]
    exact add_le_add ub up

end Packing
end IsingGraphCovers.Circuit
