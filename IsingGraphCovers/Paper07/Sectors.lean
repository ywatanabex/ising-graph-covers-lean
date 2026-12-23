module

public import IsingGraphCovers.Paper07.BP

/-! Part VII. Sign sectors of real BP roots.

An edge-signed message vector has the same sign on both darts of each
edge. For positive vertex parameters and nonzero entries, the vertex
products are positive exactly when the negative edges form an Eulerian set.
Once each such sector has one admissible root, the positive root is unique
and the total count is the size of the cycle space. The module Eulerian
computes that size. Weak and StrongField establish the sector hypotheses. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.BP
open Finset

variable {V E : Type} (G : Graph V E) [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Every vertex meets an even number of edges of `S`. -/
def Eulerian (S : Finset E) : Prop :=
  ∀ v, Even (univ.filter fun d : Dart E => head G d = v ∧ d.1 ∈ S).card

/-- The two darts of every edge carry messages of the same sign. -/
def EdgeSigned (y : Dart E → ℝ) : Prop := ∀ e, y (e, false) < 0 ↔ y (e, true) < 0

/-- The edges carrying negative messages. -/
def negEdges (y : Dart E → ℝ) : Finset E := univ.filter fun e => y (e, false) < 0

omit [Fintype E] [DecidableEq E] in
private theorem prod_pos_iff {ι : Type} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ s, y i ≠ 0) :
    0 < ∏ i ∈ s, y i ↔ Even (s.filter fun i => y i < 0).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, filter_insert]
    have ih := ih fun i hi => hy i (mem_insert_of_mem hi)
    have hya := hy a (mem_insert_self a s)
    rcases lt_or_gt_of_ne hya with hneg | hpos
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hneg), card_insert_of_notMem (fun h => ha (mem_filter.mp h).1),
        Nat.even_add_one, ← ih]
      constructor
      · intro h hp; nlinarith [mul_neg_of_neg_of_pos hneg hp]
      · intro h
        have hp : ∏ i ∈ s, y i ≤ 0 := not_lt.mp h
        have hp' : ∏ i ∈ s, y i ≠ 0 :=
          prod_ne_zero_iff.mpr fun i hi => hy i (mem_insert_of_mem hi)
        exact mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne hp hp')
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hpos.le)), ← ih]
      exact ⟨fun h => pos_of_mul_pos_right h hpos.le, fun h => mul_pos hpos h⟩

private theorem filter_neg_eq {y : Dart E → ℝ} (hs : EdgeSigned y) (v : V) :
    (univ.filter fun d : Dart E => head G d = v).filter (fun d => y d < 0) =
      univ.filter fun d : Dart E => head G d = v ∧ d.1 ∈ negEdges y := by
  ext ⟨e, s⟩
  simp only [mem_filter, mem_univ, true_and, negEdges]
  cases s
  · rfl
  · rw [hs e]

/-- With positive vertex parameters and an edge-signed message
vector without zero entries, all normalisation factors are positive exactly
when the negative edges form an Eulerian set. -/
theorem totalField_pos_iff {b : V → ℝ} {y : Dart E → ℝ} (hb : ∀ v, 0 < b v)
    (hy : ∀ d, y d ≠ 0) (hs : EdgeSigned y) :
    (∀ v, 0 < totalField G b y v) ↔ Eulerian G (negEdges y) := by
  refine forall_congr' fun v => ?_
  unfold totalField
  rw [mul_pos_iff_of_pos_left (hb v), prod_pos_iff _ _ fun d _ => hy d,
    filter_neg_eq G hs v]

variable (a : E → ℝ) (b : V → ℝ)

/-- The sector of a real root. -/
def sector (y : RealRoot G a b) : Finset E := negEdges y.val

/-- All real roots are edge-signed and have positive vertex products. -/
def SignedRoots : Prop := ∀ y : RealRoot G a b, EdgeSigned y.val ∧ ∀ v, 0 < totalField G b y.val v

/-- Exactly one admissible real root in each
Eulerian sector. -/
def OnePerSector : Prop :=
  ∀ S, Eulerian G S → ∃! y : RealRoot G a b, sector G a b y = S

theorem sector_eulerian (hb : ∀ v, 0 < b v) (hsigned : SignedRoots G a b) (y : RealRoot G a b) :
    Eulerian G (sector G a b y) :=
  (totalField_pos_iff G hb y.property.nonzero (hsigned y).1).mp (hsigned y).2

/-- Given signed roots and one root per Eulerian sector, real roots are in
bijection with Eulerian edge sets. -/
def sectorEquiv (hb : ∀ v, 0 < b v) (hsigned : SignedRoots G a b) (h1 : OnePerSector G a b) :
    RealRoot G a b ≃ {S : Finset E // Eulerian G S} :=
  Equiv.ofBijective (fun y => ⟨sector G a b y, sector_eulerian G a b hb hsigned y⟩)
    ⟨fun _ z h => (h1 _ (sector_eulerian G a b hb hsigned z)).unique
        (congrArg Subtype.val h) rfl,
     fun S => ((h1 S.1 S.2).exists).imp fun _ h => Subtype.ext h⟩

open scoped Classical in
theorem card_realRoot_eq (hb : ∀ v, 0 < b v) (hsigned : SignedRoots G a b)
    (h1 : OnePerSector G a b) :
    Nat.card (RealRoot G a b) = (univ.filter fun S : Finset E => Eulerian G S).card := by
  rw [Nat.card_congr (sectorEquiv G a b hb hsigned h1), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- The positive roots form the empty sector. -/
theorem card_positiveRoot_eq (hsigned : SignedRoots G a b)
    (h1 : OnePerSector G a b) : Nat.card (PositiveRoot G a b) = 1 := by
  have hE : Eulerian G (∅ : Finset E) := fun v => by simp
  obtain ⟨y0, hy0, huniq⟩ := h1 ∅ hE
  have hpos : ∀ d, 0 < y0.val d := by
    intro ⟨e, s⟩
    have he : e ∉ sector G a b y0 := by rw [hy0]; exact notMem_empty e
    simp only [sector, negEdges, mem_filter, mem_univ, true_and, not_lt] at he
    have hne := y0.property.nonzero
    cases s
    · exact lt_of_le_of_ne he (hne _).symm
    · exact lt_of_le_of_ne (not_lt.mp fun h => not_lt.mpr he (((hsigned y0).1 e).mpr h))
        (hne _).symm
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨y0.val, y0.property, hpos⟩, fun z => ?_⟩
  have hz : sector G a b ⟨z.val, z.property.1⟩ = ∅ := by
    simp only [sector, negEdges, filter_eq_empty_iff, mem_univ, true_implies, not_lt]
    exact fun e => (z.property.2 _).le
  have := congrArg Subtype.val (huniq ⟨z.val, z.property.1⟩ hz)
  exact Subtype.ext this

open scoped Classical in
/-- On a cover, one root per Eulerian sector together with the
cycle-space count gives the base-2 rate of real roots per sheet. -/
theorem real_rate_of_sectors [Fintype V] {M : ℕ} [NeZero M] (w : Wiring E M)
    (h : Fintype.card V ≤ Fintype.card E) (a : E × Fin M → ℝ) (b : V × Fin M → ℝ)
    (hb : ∀ v, 0 < b v) (hsigned : SignedRoots (G.lift w) a b)
    (h1 : OnePerSector (G.lift w) a b)
    (hcount : (univ.filter fun S : Finset (E × Fin M) => Eulerian (G.lift w) S).card =
      2 ^ (G.lift w).cycleRank) :
    Real.log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / Real.log 2 / M =
      ((Fintype.card E - Fintype.card V : ℕ) : ℝ) + ((G.lift w).components : ℝ) / M :=
  real_rate_of_count G w h a b ((card_realRoot_eq _ a b hb hsigned h1).trans hcount)

end IsingGraphCovers.BP
