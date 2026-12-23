module

public import Mathlib.Tactic

/-! Part VII, Appendix A. Finite polymer expansions.

For a reflexive symmetric incompatibility relation, the Mayer factor
selects pairwise compatible tuples. Reflexivity excludes repeated entries.
Expanding the factor over the edge subsets of the incompatibility graph
gives the finite formula in `Z_eq_tuple_sum_graph`. Independent families
give a product for the partition function and a sum for its logarithm.
The formal power series argument for connected clusters and the passage to
local laws are outside this module. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Cluster
open Finset

variable {P : Type*} [Fintype P] [DecidableEq P] (inc : P → P → Prop) [DecidableRel inc]

/-- A finite set of polymers is compatible if distinct members are compatible. -/
def Compatible (X : Finset P) : Prop := ∀ a ∈ X, ∀ b ∈ X, a ≠ b → ¬ inc a b

instance (X : Finset P) : Decidable (Compatible inc X) := by
  unfold Compatible; infer_instance

/-- Polymer partition function on a set `s` of polymers. -/
def Z {R : Type*} [CommRing R] (w : P → R) (s : Finset P) : R :=
  ∑ X ∈ s.powerset with Compatible inc X, ∏ a ∈ X, w a

/-- The index pairs `i < j` of an `n`-tuple. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

/-- The edge set of the incompatibility graph `g(γ)` on the index set. -/
def incEdges {n : ℕ} (γ : Fin n → P) : Finset (Fin n × Fin n) :=
  (pairs n).filter fun p => inc (γ p.1) (γ p.2)

/-- Mayer factor `∏_{i<j} (1 - 1[γ_i inc γ_j])`. -/
def mayer {R : Type*} [CommRing R] {n : ℕ} (γ : Fin n → P) : R :=
  ∏ p ∈ pairs n, (1 - if inc (γ p.1) (γ p.2) then 1 else 0)

/-- Pairwise compatibility of the entries of a tuple (at distinct indices). -/
def TupleCompat {n : ℕ} (γ : Fin n → P) : Prop := ∀ i j, i ≠ j → ¬ inc (γ i) (γ j)

instance {n : ℕ} (γ : Fin n → P) : Decidable (TupleCompat inc γ) := by
  unfold TupleCompat; infer_instance

variable {inc}

omit [Fintype P] [DecidableEq P] in
theorem mayer_eq_ite {R : Type*} [CommRing R] (hsymm : ∀ a b, inc a b → inc b a) {n : ℕ}
    (γ : Fin n → P) : (mayer inc γ : R) = if TupleCompat inc γ then 1 else 0 := by
  unfold mayer
  split_ifs with h
  · refine prod_eq_one fun p hp => ?_
    have : p.1 ≠ p.2 := ne_of_lt (mem_filter.1 hp).2
    simp [h _ _ this]
  · simp only [TupleCompat, not_forall, not_not] at h
    obtain ⟨i, j, hij, hinc⟩ := h
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact prod_eq_zero (i := (i, j)) (by simp [pairs, hlt]) (by simp [hinc])
    · exact prod_eq_zero (i := (j, i)) (by simp [pairs, hlt]) (by simp [hsymm _ _ hinc])

omit [Fintype P] [DecidableEq P] in
/-- Expansion over edge subsets of the incompatibility graph:
`∏_{i<j}(1 - 1[inc]) = ∑_{F ⊆ E(g(γ))} (-1)^{|F|}`. -/
theorem mayer_eq_sum_subsets {R : Type*} [CommRing R] {n : ℕ} (γ : Fin n → P) :
    (mayer inc γ : R) = ∑ F ∈ (incEdges inc γ).powerset, (-1 : R) ^ F.card := by
  unfold mayer incEdges
  have : ∀ p ∈ pairs n, (1 - if inc (γ p.1) (γ p.2) then (1 : R) else 0) =
      if inc (γ p.1) (γ p.2) then 1 + (-1) else 1 := by
    intro p _; split_ifs <;> ring
  rw [prod_congr rfl this, prod_ite, prod_const_one, mul_one, prod_one_add]
  refine sum_congr rfl fun F _ => ?_
  rw [prod_const]

omit [Fintype P] [DecidableRel inc] in
theorem tupleCompat_iff (hrefl : ∀ a, inc a a) {n : ℕ} (γ : Fin n → P) :
    TupleCompat inc γ ↔ Function.Injective γ ∧ Compatible inc (univ.image γ) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · by_contra hne
      exact h i j hne (hij ▸ hrefl _)
    · intro a ha b hb hab
      obtain ⟨i, -, rfl⟩ := mem_image.1 ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 hb
      exact h i j (fun e => hab (e ▸ rfl))
  · rintro ⟨hinj, hc⟩ i j hij
    exact hc _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
      (fun e => hij (hinj e))

/-- The injective `n`-tuples with image a given `n`-set `X` correspond to the
bijections `Fin n ≃ X`. -/
def tupleEquiv {n : ℕ} (X : Finset P) :
    {γ : Fin n → P // Function.Injective γ ∧ univ.image γ = X} ≃ (Fin n ≃ X) where
  toFun γ := Equiv.ofBijective
    (fun i => ⟨γ.1 i, by rcases γ with ⟨g, -, rfl⟩; exact mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => γ.2.1 (congrArg Subtype.val h), fun x => by
      have hx : (x : P) ∈ univ.image γ.1 := by rw [γ.2.2]; exact x.2
      obtain ⟨i, -, hi⟩ := mem_image.1 hx
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨fun i => (e i : P), Subtype.val_injective.comp e.injective, by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  left_inv γ := Subtype.ext (funext fun _ => rfl)
  right_inv e := Equiv.ext fun _ => Subtype.ext rfl

theorem card_tuples {n : ℕ} (X : Finset P) (hX : X.card = n) :
    (univ.filter fun γ : Fin n → P => Function.Injective γ ∧ univ.image γ = X).card
      = n.factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (tupleEquiv X)]
  have e : Fin n ≃ X := (Fintype.equivFinOfCardEq (by simp [hX])).symm
  rw [Fintype.card_equiv e, Fintype.card_fin]

/-- The tuple form at fixed length `n`:
`∑_{γ : Fin n → P} ∏ w(γ_i) · mayer γ = n! ∑_{|X| = n, X compatible} ∏_X w`. -/
theorem tuple_sum_eq {R : Type*} [CommRing R] (hrefl : ∀ a, inc a a) (hsymm : ∀ a b, inc a b → inc b a)
    (w : P → R) (n : ℕ) :
    ∑ γ : Fin n → P, (∏ i, w (γ i)) * mayer inc γ =
      n.factorial * ∑ X ∈ (univ : Finset P).powersetCard n with Compatible inc X, ∏ a ∈ X, w a := by
  simp_rw [mayer_eq_ite hsymm, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hmaps : ∀ γ ∈ (univ : Finset (Fin n → P)).filter (TupleCompat inc),
      univ.image γ ∈ ((univ : Finset P).powersetCard n).filter (Compatible inc) := by
    intro γ hγ
    have h := (tupleCompat_iff hrefl γ).1 (mem_filter.1 hγ).2
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨by rw [card_image_of_injective _ h.1, card_univ, Fintype.card_fin], h.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_congr rfl fun X hX => ?_
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hX
  have hfib : ((univ : Finset (Fin n → P)).filter (TupleCompat inc)).filter
      (fun γ => univ.image γ = X) =
      univ.filter fun γ : Fin n → P => Function.Injective γ ∧ univ.image γ = X := by
    ext γ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨((tupleCompat_iff hrefl γ).1 h1).1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(tupleCompat_iff hrefl γ).2 ⟨h1, h2 ▸ hX.2⟩, h2⟩
  rw [hfib]
  have hprod : ∀ γ ∈ univ.filter fun γ : Fin n → P => Function.Injective γ ∧ univ.image γ = X,
      ∏ i, w (γ i) = ∏ a ∈ X, w a := by
    intro γ hγ
    obtain ⟨hinj, him⟩ := (mem_filter.1 hγ).2
    rw [← him, prod_image (fun i _ j _ h => hinj h)]
  rw [sum_congr rfl hprod, sum_const, card_tuples X hX.1, nsmul_eq_mul]

/-- No tuple longer than the number of polymers survives. -/
theorem tuple_sum_eq_zero {R : Type*} [CommRing R] (hrefl : ∀ a, inc a a)
    (hsymm : ∀ a b, inc a b → inc b a) (w : P → R) {n : ℕ} (hn : Fintype.card P < n) :
    ∑ γ : Fin n → P, (∏ i, w (γ i)) * mayer inc γ = 0 := by
  rw [tuple_sum_eq hrefl hsymm, powersetCard_eq_empty.2 (by rw [card_univ]; exact hn)]
  simp

theorem Z_eq_sum_card {R : Type*} [CommRing R] (w : P → R) {N : ℕ} (hN : Fintype.card P ≤ N) :
    Z inc w univ = ∑ n ∈ range (N + 1),
      ∑ X ∈ (univ : Finset P).powersetCard n with Compatible inc X, ∏ a ∈ X, w a := by
  unfold Z
  rw [sum_filter]
  have : (univ : Finset P).powerset =
      (range (N + 1)).biUnion fun n => (univ : Finset P).powersetCard n := by
    ext X
    simp only [mem_powerset, subset_univ, mem_biUnion, mem_range, mem_powersetCard, true_and,
      true_iff]
    exact ⟨X.card, by have := X.card_le_univ; omega, rfl⟩
  rw [this, sum_biUnion]
  · refine sum_congr rfl fun n _ => ?_
    rw [sum_filter]
  · intro a _ b _ hab
    exact disjoint_left.2 fun X ha hb => hab ((mem_powersetCard.1 ha).2.symm.trans
      (mem_powersetCard.1 hb).2)

/-- **Tuple form of the polymer partition function.** Over a field of
characteristic zero, for every `N ≥ |P|`,
`Z = ∑_{n ≤ N} (1/n!) ∑_{(γ_1,…,γ_n)} ∏_i w(γ_i) ∏_{i<j}(1 - 1[γ_i inc γ_j])`,
the empty tuple included. -/
theorem Z_eq_tuple_sum {K : Type*} [Field K] [CharZero K] (hrefl : ∀ a, inc a a)
    (hsymm : ∀ a b, inc a b → inc b a) (w : P → K) {N : ℕ} (hN : Fintype.card P ≤ N) :
    Z inc w univ = ∑ n ∈ range (N + 1),
      ((n.factorial : K))⁻¹ * ∑ γ : Fin n → P, (∏ i, w (γ i)) * mayer inc γ := by
  rw [Z_eq_sum_card w hN]
  refine sum_congr rfl fun n _ => ?_
  rw [tuple_sum_eq hrefl hsymm, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast n.factorial_ne_zero),
    one_mul]

/-- The same, with the Mayer factor expanded over the edge subsets of the
incompatibility graph. -/
theorem Z_eq_tuple_sum_graph {K : Type*} [Field K] [CharZero K] (hrefl : ∀ a, inc a a)
    (hsymm : ∀ a b, inc a b → inc b a) (w : P → K) {N : ℕ} (hN : Fintype.card P ≤ N) :
    Z inc w univ = ∑ n ∈ range (N + 1),
      ((n.factorial : K))⁻¹ * ∑ γ : Fin n → P,
        (∏ i, w (γ i)) * ∑ F ∈ (incEdges inc γ).powerset, (-1 : K) ^ F.card := by
  rw [Z_eq_tuple_sum hrefl hsymm w hN]
  simp_rw [mayer_eq_sum_subsets]

/-- **Locality.** If `s` and `t` are disjoint and mutually compatible, the
partition function factorizes. -/
theorem Z_union {R : Type*} [CommRing R] (w : P → R) {s t : Finset P} (hst : Disjoint s t)
    (hcross : ∀ a ∈ s, ∀ b ∈ t, ¬ inc a b ∧ ¬ inc b a) :
    Z inc w (s ∪ t) = Z inc w s * Z inc w t := by
  unfold Z
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 ∪ p.2) (fun X => (X ∩ s, X ∩ t)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_filter, mem_powerset] at hp ⊢
    obtain ⟨⟨hA, cA⟩, ⟨hB, cB⟩⟩ := hp
    refine ⟨union_subset_union hA hB, ?_⟩
    intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact cA a ha b hb hab
    · exact (hcross a (hA ha) b (hB hb)).1
    · exact (hcross b (hA hb) a (hB ha)).2
    · exact cB a ha b hb hab
  · intro X hX
    simp only [mem_product, mem_filter, mem_powerset] at hX ⊢
    refine ⟨⟨inter_subset_right, fun a ha b hb => hX.2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩,
      ⟨inter_subset_right, fun a ha b hb => hX.2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩⟩
  · intro p hp
    simp only [mem_product, mem_filter, mem_powerset] at hp
    obtain ⟨⟨hA, -⟩, ⟨hB, -⟩⟩ := hp
    have h1 : (p.1 ∪ p.2) ∩ s = p.1 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hA,
        disjoint_iff_inter_eq_empty.1 ((hst.symm.mono_left hB)), union_empty]
    have h2 : (p.1 ∪ p.2) ∩ t = p.2 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hB,
        disjoint_iff_inter_eq_empty.1 (hst.mono_left hA), empty_union]
    simp [h1, h2]
  · intro X hX
    simp only [mem_filter, mem_powerset] at hX
    simp only
    rw [← inter_union_distrib_left, inter_eq_left.2 hX.1]
  · intro p hp
    simp only [mem_product, mem_filter, mem_powerset] at hp
    exact (prod_union ((hst.mono_left hp.1.1).mono_right hp.2.1)).symm

/-- For positive real weights the logarithm of the partition function is
additive over mutually compatible parts. -/
theorem log_Z_union (w : P → ℝ) (hw : ∀ a, 0 < w a) {s t : Finset P} (hst : Disjoint s t)
    (hcross : ∀ a ∈ s, ∀ b ∈ t, ¬ inc a b ∧ ¬ inc b a) :
    Real.log (Z inc w (s ∪ t)) = Real.log (Z inc w s) + Real.log (Z inc w t) := by
  have hpos : ∀ u : Finset P, 0 < Z inc w u := by
    intro u
    unfold Z
    refine sum_pos (fun X _ => prod_pos fun a _ => hw a) ⟨∅, ?_⟩
    rw [mem_filter]
    exact ⟨empty_mem_powerset _, by simp [Compatible]⟩
  rw [Z_union w hst hcross, Real.log_mul (hpos s).ne' (hpos t).ne']

/-! ### The single-polymer example -/

/-- One polymer, incompatible with itself. -/
def selfInc : Unit → Unit → Prop := fun _ _ => True

instance : DecidableRel selfInc := fun _ _ => isTrue trivial

/-- For one polymer of weight `x` the tuple expansion reproduces `Z = 1 + x`:
only the tuples `()` and `(γ)` survive the Mayer factor. -/
theorem single_polymer_Z {K : Type*} [Field K] [CharZero K] (x : K) (N : ℕ) (hN : 1 ≤ N) :
    Z selfInc (fun _ => x) univ = 1 + x ∧
      Z selfInc (fun _ => x) univ = ∑ n ∈ range (N + 1),
        ((n.factorial : K))⁻¹ * ∑ γ : Fin n → Unit, (∏ _i : Fin n, x) * mayer selfInc γ := by
  refine ⟨?_, Z_eq_tuple_sum (fun _ => trivial) (fun _ _ _ => trivial) _ (by simpa using hN)⟩
  unfold Z
  rw [show (univ : Finset Unit).powerset = {∅, {()}} by decide]
  rw [sum_filter, sum_pair (by decide)]
  simp [Compatible]

/-- The repeated cluster `(γ, γ)`: its incompatibility graph is `K₂` (the single
pair `(0,1)`), whose only connected spanning subgraph is the edge itself, so its
Ursell coefficient is `-1`; with the factor `1/2!` it contributes `-x²/2`. This
is the coefficient of `x²` in `log(1+x)`, lost if `x² = 0`. Formalized here:
the edge set of `g((γ,γ))` and the arithmetic; the connectivity count is by
inspection. -/
theorem single_polymer_repeated_cluster :
    incEdges selfInc (fun _ : Fin 2 => ()) = {((0 : Fin 2), (1 : Fin 2))} ∧
      ((Nat.factorial 2 : ℚ))⁻¹ * (-1) = -1 / 2 := by
  refine ⟨by decide, by norm_num⟩

end IsingGraphCovers.Cluster
