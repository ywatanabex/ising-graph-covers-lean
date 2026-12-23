module

public import IsingGraphCovers.Paper08.Majority

/-! Hamming estimates for Proposition 5.7.

The word estimates control the cost of changing the generators and
extending their action by fixed points. Given a nearby exact action,
`repair_near` produces commuting permutations. The elementary construction
`stabHom` has a bound depending on the group order. The uniform stability
theorem of Becker and Chapman is a separate input to the paper. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Stabilize
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Hamming distance -/

/-- Number of points where two permutations differ. -/
def hdist (σ τ : Equiv.Perm X) : ℕ := (univ.filter fun x => σ x ≠ τ x).card

@[simp] theorem hdist_self (σ : Equiv.Perm X) : hdist σ σ = 0 := by simp [hdist]

theorem hdist_comm (σ τ : Equiv.Perm X) : hdist σ τ = hdist τ σ := by
  unfold hdist
  congr 1
  ext x
  simp [ne_comm]

theorem hdist_triangle (σ τ υ : Equiv.Perm X) : hdist σ υ ≤ hdist σ τ + hdist τ υ := by
  unfold hdist
  calc _ ≤ ((univ.filter fun x => σ x ≠ τ x) ∪ (univ.filter fun x => τ x ≠ υ x)).card := by
        apply card_le_card
        intro x
        simp only [mem_filter, mem_univ, true_and, mem_union]
        intro h
        by_contra hc
        simp only [not_or, not_not] at hc
        exact h (hc.1.trans hc.2)
    _ ≤ _ := card_union_le _ _

theorem hdist_mul_left (ρ σ τ : Equiv.Perm X) : hdist (ρ * σ) (ρ * τ) = hdist σ τ := by
  unfold hdist
  congr 1
  ext x
  simp

theorem hdist_mul_right (σ τ ρ : Equiv.Perm X) : hdist (σ * ρ) (τ * ρ) = hdist σ τ := by
  unfold hdist
  apply card_bij' (fun x _ => ρ x) (fun y _ => ρ.symm y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa using (mem_filter.mp hy).2
  · intros; simp
  · intros; simp

theorem hdist_mul_le (σ σ' τ τ' : Equiv.Perm X) :
    hdist (σ * τ) (σ' * τ') ≤ hdist σ σ' + hdist τ τ' := by
  calc hdist (σ * τ) (σ' * τ') ≤ hdist (σ * τ) (σ * τ') + hdist (σ * τ') (σ' * τ') :=
        hdist_triangle _ _ _
    _ = hdist τ τ' + hdist σ σ' := by rw [hdist_mul_left, hdist_mul_right]
    _ = _ := add_comm _ _

theorem hdist_inv (σ τ : Equiv.Perm X) : hdist σ⁻¹ τ⁻¹ = hdist σ τ := by
  calc hdist σ⁻¹ τ⁻¹ = hdist (σ * σ⁻¹) (σ * τ⁻¹) := (hdist_mul_left _ _ _).symm
    _ = hdist (1 * τ) (σ * τ⁻¹ * τ) := by
        rw [hdist_mul_right, mul_inv_cancel]
    _ = hdist σ τ := by rw [one_mul, inv_mul_cancel_right, hdist_comm]

/-- `P` and `ρ` commute up to `hdist (P * ρ) (ρ * P)` points. Replacing `ρ`
by `σ` changes this count by at most twice their distance. -/
theorem hdist_comm_change (P ρ σ : Equiv.Perm X) :
    hdist (P * ρ) (ρ * P) ≤ hdist (P * σ) (σ * P) + 2 * hdist ρ σ := by
  have h1 := hdist_triangle (P * ρ) (P * σ) (ρ * P)
  have h2 := hdist_triangle (P * σ) (σ * P) (ρ * P)
  rw [hdist_mul_left] at h1
  rw [hdist_mul_right, hdist_comm σ ρ] at h2
  omega

/-! ### Words and relators -/

variable {S : Type}

/-- Value of a word in walking order; `true` marks an inverse letter (the
convention of `Wiring.follow`). -/
def evalWord (σ : S → Equiv.Perm X) : List (S × Bool) → Equiv.Perm X
  | [] => 1
  | (s, b) :: l => evalWord σ l * (if b then (σ s)⁻¹ else σ s)

theorem hdist_evalWord (σ σ' : S → Equiv.Perm X) (w : List (S × Bool)) :
    hdist (evalWord σ w) (evalWord σ' w) ≤ (w.map fun p => hdist (σ p.1) (σ' p.1)).sum := by
  induction w with
  | nil => simp [evalWord]
  | cons p l ih =>
    obtain ⟨s, b⟩ := p
    simp only [evalWord, List.map_cons, List.sum_cons]
    refine (hdist_mul_le _ _ _ _).trans ?_
    have hl : hdist (if b then (σ s)⁻¹ else σ s) (if b then (σ' s)⁻¹ else σ' s) =
        hdist (σ s) (σ' s) := by
      cases b <;> simp [hdist_inv]
    rw [hl]
    omega

/-- Number of points moved by the relator `w`. -/
def viol (σ : S → Equiv.Perm X) (w : List (S × Bool)) : ℕ := hdist (evalWord σ w) 1

/-- Changing the generators moves each relator's violation count by at most
the sum over its letters of the generator changes. -/
theorem viol_le (σ σ' : S → Equiv.Perm X) (w : List (S × Bool)) :
    viol σ' w ≤ viol σ w + (w.map fun p => hdist (σ p.1) (σ' p.1)).sum := by
  unfold viol
  have h1 := hdist_triangle (evalWord σ' w) (evalWord σ w) 1
  have h2 := hdist_evalWord σ σ' w
  have h3 := hdist_comm (evalWord σ' w) (evalWord σ w)
  omega

/-! ### Added points -/

section Added
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Extension by the identity on the added points `A`. -/
abbrev extend (σ : Equiv.Perm X) : Equiv.Perm (X ⊕ A) := σ.sumCongr 1

theorem hdist_sumCongr (σ τ : Equiv.Perm X) :
    hdist (extend (A := A) σ) (extend τ) = hdist σ τ := by
  unfold hdist
  rw [card_filter, card_filter, Fintype.sum_sum_type]
  simp

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem extend_mul (σ τ : Equiv.Perm X) :
    extend (A := A) (σ * τ) = extend σ * extend τ := by
  ext x; cases x <;> simp

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem extend_inv (σ : Equiv.Perm X) : extend (A := A) σ⁻¹ = (extend σ)⁻¹ := by
  ext x; cases x <;> simp

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem evalWord_extend (σ : S → Equiv.Perm X) (w : List (S × Bool)) :
    evalWord (fun s => extend (A := A) (σ s)) w = extend (evalWord σ w) := by
  induction w with
  | nil => ext x; cases x <;> simp [evalWord]
  | cons p l ih =>
    obtain ⟨s, b⟩ := p
    cases b
    · show evalWord _ l * extend (σ s) = extend (evalWord σ l * σ s)
      rw [ih, extend_mul]
    · show evalWord _ l * (extend (σ s))⁻¹ = extend (evalWord σ l * (σ s)⁻¹)
      rw [ih, extend_mul, extend_inv]

/-- Relator violations do not change when the generators are extended by the
identity on added points. -/
theorem viol_sumCongr (σ : S → Equiv.Perm X) (w : List (S × Bool)) :
    viol (fun s => extend (A := A) (σ s)) w = viol σ w := by
  unfold viol
  rw [evalWord_extend, show (1 : Equiv.Perm (X ⊕ A)) = extend 1 by ext x; cases x <;> simp,
    hdist_sumCongr]

/-- Each added point is a fixed point of the extension. -/
theorem card_fixed_sumCongr (σ : Equiv.Perm X) :
    (univ.filter fun x => extend (A := A) σ x = x).card =
      (univ.filter fun x => σ x = x).card + Fintype.card A := by
  rw [card_filter, card_filter, Fintype.sum_sum_type]
  simp

end Added

/-! ### Repair near an exact action -/

section Near
variable {K : Type} [Group K] [Fintype K]

/-- Majority repair near an exact action. Let `ρ` be an exact action of a finite group `K` on `X`,
and `σ' a` permutations within `c` points of `ρ a`. If `P` commutes with each
`σ' a` up to `d` points, then some `Q` commuting with `ρ` differs from `P` in
at most `2(d + 2c)` points. -/
theorem repair_near (ρ : K →* Equiv.Perm X) (σ' : K → Equiv.Perm X) (P : Equiv.Perm X)
    {c d : ℕ} (hc : ∀ a, hdist (ρ a) (σ' a) ≤ c)
    (hd : ∀ a, hdist (P * σ' a) (σ' a * P) ≤ d) :
    ∃ Q : Equiv.Perm X, (∀ a x, Q (ρ a x) = ρ a (Q x)) ∧
      hdist Q P ≤ 2 * (d + 2 * c) := by
  let _ : MulAction K X := MulAction.compHom X ρ
  obtain ⟨Q, hQ, hcount⟩ := Repair.repair K P
  refine ⟨Q, fun a x => hQ a x, ?_⟩
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hterm : ∀ a : K, (univ.filter fun x => P (a • x) ≠ a • P x).card ≤ d + 2 * c := by
    intro a
    have h := hdist_comm_change P (ρ a) (σ' a)
    have e : (univ.filter fun x => P (a • x) ≠ a • P x).card = hdist (P * ρ a) (ρ a * P) := rfl
    rw [e]
    have := hd a
    have := hc a
    omega
  have hs : ∑ a : K, (univ.filter fun x => P (a • x) ≠ a • P x).card ≤
      Fintype.card K * (d + 2 * c) := by
    calc _ ≤ ∑ _a : K, (d + 2 * c) := sum_le_sum fun a _ => hterm a
      _ = _ := by simp
  have : Fintype.card K * hdist Q P ≤ Fintype.card K * (2 * (d + 2 * c)) := by
    unfold hdist
    calc _ ≤ _ := hcount
      _ ≤ 2 * (Fintype.card K * (d + 2 * c)) := Nat.mul_le_mul_left 2 hs
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hK

end Near

/-! ### Elementary stabilization by removing points -/

section Stab
variable {K : Type} [Group K] [Fintype K] (σ : K → Equiv.Perm X)

/-- Points where the identity or a multiplication rule fails. -/
def Bad : Finset X :=
  univ.filter fun x => σ 1 x ≠ x ∨ ∃ a b, σ a (σ b x) ≠ σ (a * b) x

/-- The violation set is bounded by the total multiplication defect. -/
theorem card_bad_le :
    (Bad σ).card ≤ hdist (σ 1) 1 + ∑ a, ∑ b, hdist (σ a * σ b) (σ (a * b)) := by
  classical
  have hsub : Bad σ ⊆ (univ.filter fun x => σ 1 x ≠ (1 : Equiv.Perm X) x) ∪
      (univ ×ˢ univ).biUnion fun p : K × K =>
        univ.filter fun x => (σ p.1 * σ p.2) x ≠ σ (p.1 * p.2) x := by
    intro x hx
    simp only [Bad, mem_filter, mem_univ, true_and] at hx
    rcases hx with h | ⟨a, b, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by simpa using h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(a, b), by simp,
        mem_filter.mpr ⟨mem_univ _, by simpa using h⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add le_rfl ((card_biUnion_le).trans ?_)
  rw [sum_product]
  rfl

/-- Points none of whose images lies in `Bad σ`. -/
def Good : Finset X := univ.filter fun x => x ∉ Bad σ ∧ ∀ c, σ c x ∉ Bad σ

variable {σ}

theorem good_one {x : X} (hx : x ∈ Good σ) : σ 1 x = x := by
  have h := (mem_filter.mp hx).2.1
  simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_not] at h
  exact h.1

theorem good_mul {x : X} (hx : x ∈ Good σ) (a b : K) : σ a (σ b x) = σ (a * b) x := by
  have h := (mem_filter.mp hx).2.1
  simp only [Bad, mem_filter, mem_univ, true_and, not_or, not_exists, not_not] at h
  exact h.2 a b

theorem good_smul {x : X} (hx : x ∈ Good σ) (a : K) : σ a x ∈ Good σ := by
  refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2 a, fun c => ?_⟩
  rw [good_mul hx]
  exact (mem_filter.mp hx).2.2 (c * a)

variable (σ)

theorem card_not_good :
    (univ.filter fun x => x ∉ Good σ).card ≤ (Fintype.card K + 1) * (Bad σ).card := by
  classical
  have hsub : (univ.filter fun x => x ∉ Good σ) ⊆
      Bad σ ∪ univ.biUnion fun c : K => univ.filter fun x => σ c x ∈ Bad σ := by
    intro x hx
    simp only [Good, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at hx
    by_cases hb : x ∈ Bad σ
    · exact mem_union_left _ hb
    · obtain ⟨c, hc⟩ := hx hb
      exact mem_union_right _ (mem_biUnion.mpr ⟨c, mem_univ _, by simpa using hc⟩)
  have hpre : ∀ c : K, (univ.filter fun x => σ c x ∈ Bad σ).card = (Bad σ).card := by
    intro c
    apply card_bij' (fun x _ => σ c x) (fun y _ => (σ c).symm y)
    · intro x hx; simpa using hx
    · intro y hy; simpa using hy
    · intros; simp
    · intros; simp
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := (card_biUnion_le (s := univ) (t := fun c : K => univ.filter fun x => σ c x ∈ Bad σ))
  simp only [hpre, sum_const, card_univ, smul_eq_mul] at this
  nlinarith

/-- `σ a` on `Good σ`, the identity elsewhere. -/
def stab (a : K) : Equiv.Perm X where
  toFun x := if x ∈ Good σ then σ a x else x
  invFun y := if y ∈ Good σ then σ a⁻¹ y else y
  left_inv x := by
    by_cases hx : x ∈ Good σ
    · simp [hx, good_smul hx, good_mul hx, good_one hx]
    · simp [hx]
  right_inv y := by
    by_cases hy : y ∈ Good σ
    · simp [hy, good_smul hy, good_mul hy, good_one hy]
    · simp [hy]

theorem stab_apply_good {x : X} (hx : x ∈ Good σ) (a : K) : stab σ a x = σ a x := by
  simp [stab, hx]

theorem stab_one : stab σ 1 = 1 := by
  ext x
  by_cases hx : x ∈ Good σ
  · simp [stab, hx, good_one hx]
  · simp [stab, hx]

theorem stab_mul (a b : K) : stab σ (a * b) = stab σ a * stab σ b := by
  ext x
  by_cases hx : x ∈ Good σ
  · simp [stab, hx, good_smul hx, good_mul hx]
  · simp [stab, hx]

/-- The stabilized exact action. -/
def stabHom : K →* Equiv.Perm X where
  toFun := stab σ
  map_one' := stab_one σ
  map_mul' := stab_mul σ

/-- **Elementary stabilization.** For every map `σ : K → Perm X` of a finite
group, `stabHom σ` is an exact action agreeing with `σ a` off at most
`(|K|+1) · #Bad σ` points, and `#Bad σ` is bounded by the multiplication
defect (`card_bad_le`). -/
theorem hdist_stab (a : K) :
    hdist (stabHom σ a) (σ a) ≤ (Fintype.card K + 1) * (Bad σ).card := by
  refine le_trans (card_le_card ?_) (card_not_good σ)
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  intro hg
  exact hx (stab_apply_good σ hg a)

/-- Elementary repair without added points.
Any permutation `P` that commutes with each `σ a` up to `d` points can be
changed in at most `2(d + 2(|K|+1)·#Bad σ)` points to commute with the
stabilized exact action. -/
theorem repair_stab (P : Equiv.Perm X) {d : ℕ}
    (hd : ∀ a, hdist (P * σ a) (σ a * P) ≤ d) :
    ∃ Q : Equiv.Perm X, (∀ a x, Q (stabHom σ a x) = stabHom σ a (Q x)) ∧
      hdist Q P ≤ 2 * (d + 2 * ((Fintype.card K + 1) * (Bad σ).card)) :=
  repair_near (stabHom σ) σ P (hdist_stab σ) hd

end Stab

end IsingGraphCovers.Stabilize
