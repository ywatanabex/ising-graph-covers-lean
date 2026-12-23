module

public import IsingGraphCovers.Paper08.Compression
public import Mathlib.Tactic.Linarith

/-! Proposition 5.9. Quantitative inputs are uniform in the finite set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVIII
open Approximate Finset
open scoped Classical
variable {S X : Type} [Fintype X] {R : Relations S}

theorem H_zero (hR : TrivialFinite R) (B : Tuple S X) (h : H R B = 0) :
    IsEmpty X := by
  have hc (x : X) : charge R B x = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h x (mem_univ _)
  have ht := hR B (fun w hw x => zero_failures.mp
    (Nat.add_eq_zero_iff.mp (hc x)).1 w hw)
  exact ⟨fun x => by simpa [charge, ht x] using hc x⟩

/-- Every nonempty invariant block pays at least one unit, including
singleton orbits with zero violations. -/
theorem blocks_le (hR : TrivialFinite R) (B : Tuple S X) {I : Type} [Fintype I]
    (q : X → I) (onto : Function.Surjective q) (inv : ∀ s x, q (B s x) = q x) :
    Fintype.card I ≤ H R B := by
  unfold H
  rw [← sum_fiberwise univ q]
  calc
    _ = ∑ _ : I, (1 : ℕ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      let p := fun x => q x = i
      have hp : ∀ s x, p (B s x) ↔ p x := fun s x => by simp [p, inv s x]
      have eq : (∑ x : X with q x = i, charge R B x) = H R (restrict B p hp) := by
        unfold H
        simp only [restrict_charge]
        exact sum_subtype _ (p := p) (by simp [p]) _
      rw [eq]
      apply Nat.pos_of_ne_zero
      intro h
      obtain ⟨x,hx⟩ := onto i
      exact (H_zero hR _ h).false ⟨x,hx⟩

theorem split_fixed (P : Equiv.Perm X) (p : X → Prop)
    (hp : ∀ x, p (P x) ↔ p x) :
    fixed P = fixed (P.subtypePerm hp) +
      fixed (P.subtypePerm (p := fun x => ¬p x) (fun x => not_congr (hp x))) := by
  unfold fixed
  simp only [card_filter]
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun x => if P x = x then 1 else 0)]
  simp only [← Subtype.val_inj, Equiv.Perm.subtypePerm_apply]

theorem remove_common (s : S) (A : ℕ)
    (bound : ∀ {Y : Type} [Fintype Y] (B : Tuple S Y), fixed (B s) ≤ A * H R B)
    (B : Tuple S X) : fixed (B s) ≤ f B + A * D R B := by
  have hp (t : S) (x : X) : common B (B t x) ↔ common B x := by
    constructor
    · intro h
      rwa [(B t).injective (h t)] at h
    · intro h
      rwa [h t]
  let C := restrict B (fun x => ¬ common B x) (fun t x => not_congr (hp t x))
  have e : H R C = D R B := by
    unfold H D
    rw [← Fintype.sum_subtype_add_sum_subtype (common B) (fun x => failures B x R)]
    have z : ∑ x : {x // common B x}, failures B x.val R = 0 :=
      sum_eq_zero fun x _ => zero_failures.mpr fun w _ => common_eval x.property w
    rw [z, zero_add]
    refine sum_congr rfl fun x _ => ?_
    unfold C
    rw [restrict_charge, charge, ite_eq_right x.property, add_zero]
  have e' : fixed ((B s).subtypePerm (hp s)) = f B := by
    have hf (x : {x // common B x}) : (B s).subtypePerm (hp s) x = x :=
      Subtype.ext (x.property s)
    simp only [fixed, hf, filter_true, f, card_univ, Fintype.card_subtype]
  rw [split_fixed (B s) _ (hp s), e', ← e]
  exact Nat.add_le_add_left (bound C) _

section Action
variable {K Y : Type} [Group K] [Fintype K] [MulAction K Y] [Fintype Y]

def nonfree := (univ.filter fun y : Y => ¬ Free K y).card

theorem nonfree_bound (m : ℕ)
    (ha : ∀ a : K, a ≠ 1 → (univ.filter fun y : Y => a • y = y).card ≤ m) :
    nonfree (K := K) (Y := Y) ≤ Fintype.card K * m := by
  let F := fun a : K => univ.filter fun y : Y => a ≠ 1 ∧ a • y = y
  calc
    _ ≤ (univ.biUnion F).card := by
      refine card_le_card fun y hy => ?_
      have h := (mem_filter.mp hy).2
      unfold Free at h
      push Not at h
      obtain ⟨a, he, hn⟩ := h
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨mem_univ _,hn,he⟩⟩
    _ ≤ ∑ a, (F a).card := card_biUnion_le
    _ ≤ ∑ _ : K, m := by
      apply sum_le_sum
      intro a _
      by_cases h : a = 1
      · simp [F, h]
      · simpa [F,h] using ha a h
    _ = _ := by simp

omit [Fintype K] in
theorem other_card :
    Fintype.card {o : Orbits K Y // ¬FreeOrbit o} ≤ nonfree (K := K) (Y := Y) := by
  rw [Fintype.card_subtype]
  refine card_le_card_of_surjOn (proj K) ?_
  rintro o ho
  obtain ⟨y,rfl⟩ := Quotient.mk''_surjective o
  exact ⟨y,mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp ho).2
    (freeOrbit_mk.mpr h)⟩,rfl⟩

theorem average_bound {B : Tuple S Y} (hB : ∀ s, Commutes (K := K) (B s))
    (s : S) (p d : ℕ)
    (ht : ∀ a : K, p ≤ (univ.filter fun y => a • B s y = y).card + d) :
    p ≤ fixed (freeTuple hB s) + fixed (otherTuple hB s) + d := by
  have h := sum_le_sum (s := univ) fun a _ => ht a
  rw [sum_add_distrib, card_twisted_fixed (hB s)] at h
  simp only [sum_const, card_univ, smul_eq_mul, ← Nat.mul_add] at h
  have h' : p ≤ fixed (quotientTuple hB s) + d :=
    by
      have he : fixed (quotientTuple hB s) =
          (univ.filter fun o => induced (hB s) o = o).card := by
        unfold fixed
        congr 1
        ext o
        simp only [mem_filter]
        rfl
      rw [he]
      exact Nat.le_of_mul_le_mul_left h Fintype.card_pos
  rw [split_fixed _ FreeOrbit (preservesFree hB s)] at h'
  exact h'

end Action

/-- A fixed auxiliary group at a scale where the repair cost contracts.
The two fixed-point comparisons come from conjugacy and the Hamming
bounds. The last field is the small-coefficient estimate of Lemma 5.5
at a second fixed scale. -/
structure SwapInput (R : Relations S) (s : S) (K : Type) [Group K] [Fintype K]
    (C : ℕ) : Prop where
  repair : ∀ {X : Type} [Fintype X] (T : Tuple S X),
    ∃ (Y : Type) (_ : Fintype Y) (_ : MulAction K Y) (B : Tuple S Y),
      (∀ t, Commutes (K := K) (B t)) ∧
      4 * H R B ≤ Fintype.card K * H R T ∧
      (∀ a : K, fixed (T s) ≤ (univ.filter fun y => a • B s y = y).card + C * D R T) ∧
      (∀ a : K, a ≠ 1 → (univ.filter fun y : Y => a • y = y).card ≤
        fixed (T s) + C * D R T)
  large : 4 * Fintype.card K ≤ C
  average : ∀ {Z : Type} [Fintype Z] (U : Tuple S Z),
    ∃ (I : Type) (_ : Fintype I) (q : Z → I), Function.Surjective q ∧
      (∀ t z, q (U t z) = q z) ∧
      4 * Fintype.card K * fixed (U s) ≤ Fintype.card Z +
        4 * Fintype.card K * Fintype.card I + C * D R U

variable {K : Type} [Group K] [Fintype K] {C : ℕ} {s : S}

theorem swap_step (hR : TrivialFinite R) (h : SwapInput R s K C)
    (T : Tuple S X) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Tuple S Z),
      4 * H R U ≤ H R T ∧ 3 * fixed (T s) ≤ 4 * fixed (U s) + 7 * C * H R T := by
  obtain ⟨Y, fy, act, B, hb, hr, ht, ha⟩ := h.repair T
  let L := Fintype.card K
  let U := freeTuple hb
  let V := otherTuple hb
  have hc : L * H R U + H R V ≤ H R B := compression hb hR
  have hl : 0 < L := Fintype.card_pos
  have hd : C * D R T ≤ C * H R T := by rw [H_eq]; gcongr; omega
  refine ⟨_, inferInstance, U, Nat.le_of_mul_le_mul_left ?_ hl, ?_⟩
  · change 4 * H R B ≤ L * H R T at hr
    linarith
  · have hn := other_card (K := K) (Y := Y) |>.trans (nonfree_bound _ ha)
    obtain ⟨I, fi, q, onto, inv, avg⟩ := h.average V
    have hs : 4 * Fintype.card K * fixed (V s) ≤
        Fintype.card {o : Orbits K Y // ¬FreeOrbit o} + 2 * C * H R V := by
      have hd' : D R V ≤ H R V := by rw [H_eq]; omega
      linarith only [avg, Nat.mul_le_mul h.large (blocks_le hR V q onto inv),
        Nat.mul_le_mul_left C hd']
    have hv : H R V ≤ L * H R T := by
      change 4 * H R B ≤ L * H R T at hr
      omega
    have h1 : 4 * fixed (V s) ≤ fixed (T s) + 3 * (C * H R T) := by
      apply Nat.le_of_mul_le_mul_left _ hl
      unfold L at *
      linarith only [hs, hn, Nat.mul_le_mul_left C hv, Nat.mul_le_mul_left (Fintype.card K) hd]
    have h2 : fixed (T s) ≤ fixed (U s) + fixed (V s) + C * D R T :=
      average_bound hb s _ _ ht
    linarith only [h1, h2, hd]

/-- Strong induction in the integer cost, allowing the underlying set
to change at every step. -/
theorem swap_bound (hR : TrivialFinite R) (h : SwapInput R s K C)
    (T : Tuple S X) : fixed (T s) ≤ 4 * C * H R T := by
  generalize hn : H R T = n
  induction n using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_cases h0 : n = 0
    · have := H_zero hR T (hn.trans h0)
      simp [fixed]
    obtain ⟨Z, fz, U, hc, hs⟩ := swap_step hR h T
    have hu := ih (H R U) (by omega) U rfl
    rw [← hn]
    linarith only [hu, hs, Nat.mul_le_mul_left (4 * C) hc]

theorem proposition59 (hR : TrivialFinite R) (h : SwapInput R s K C)
    (T : Tuple S X) : fixed (T s) ≤ f T + 4 * C * D R T :=
  remove_common s (4 * C) (fun B => swap_bound hR h B) T

/-- The non-free estimate also applies at other fixed repair scales. -/
theorem nonfree_linear (hR : TrivialFinite R) (h : SwapInput R s K C)
    (T : Tuple S X) {J Y : Type} [Group J] [Fintype J] [MulAction J Y] [Fintype Y]
    (c : ℕ) (ha : ∀ a : J, a ≠ 1 →
      (univ.filter fun y : Y => a • y = y).card ≤ fixed (T s) + c * D R T) :
    nonfree (K := J) (Y := Y) ≤ Fintype.card J * ((4*C + c) * H R T) := by
  apply (nonfree_bound _ ha).trans
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  exact Nat.add_le_add (swap_bound hR h T) (Nat.mul_le_mul_left _ (by rw [H_eq]; omega))

end IsingGraphCovers.PaperVIII
