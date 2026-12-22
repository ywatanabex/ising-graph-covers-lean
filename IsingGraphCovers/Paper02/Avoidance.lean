module
public import IsingGraphCovers.Paper01.HiddenInputs

/-! Rewire without creating new matches with a prescribed permutation.
Each forbidden match is marked by one bit. A permutation depending only
on these bits moves every marked position, and each move has a marked
endpoint. This works even on slices of size zero or one. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Finset
open scoped Classical
variable {D : Type} {m : ℕ}

theorem repair_exists {α : Type} [Fintype α] (b : α → Bool) :
    ∃ p : Equiv.Perm α, (∀ i, b i → p i = i → ∀ j, j = i) ∧
      ∀ i, p i ≠ i → b i ∨ b (p i) := by
  let good (p : Equiv.Perm α) := ∀ i, p i ≠ i → b i ∨ b (p i)
  let moved (p : Equiv.Perm α) := univ.filter fun i => p i ≠ i
  have ne : (univ.filter good).Nonempty :=
    ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ h => (h rfl).elim⟩⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image _ (fun p => (moved p).card) ne
  have g := (mem_filter.mp hp).2
  refine ⟨p,?_,g⟩
  intro i bi pi j
  by_contra hj
  let q := p * Equiv.swap i j
  have qi : q i = p j := by simp [q]
  have qj : q j = i := by simp [q,pi]
  have eq (k) (i' : k ≠ i) (j' : k ≠ j) : q k = p k := by
    simp only [q,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne i' j']
  have gq : good q := by
    intro k h
    by_cases a : k = i
    · exact Or.inl (a.symm ▸ bi)
    by_cases c : k = j
    · exact Or.inr (by rwa [c,qj])
    rw [eq k a c] at h ⊢
    exact g k h
  have sub : moved p ⊂ moved q := by
    constructor
    · intro k hk
      have h := (mem_filter.mp hk).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases c : k = j
      · rwa [c,qj,ne_comm]
      rw [eq k (by rintro rfl; exact h pi) c]
      exact h
    · intro h
      have hi : i ∈ moved q :=
        mem_filter.mpr ⟨mem_univ _,fun a => hj (p.injective (qi.symm.trans (a.trans pi.symm)))⟩
      exact (mem_filter.mp (h hi)).2 pi
  exact (card_lt_card sub).not_ge (hmax q (mem_filter.mpr ⟨mem_univ _,gq⟩))

def Avoid (S : Inputs D m) (v w : Wiring D m) := ∀ d i, (d,i) ∈ S → w d i ≠ v d i

variable {S : Inputs D m} {w v : Wiring D m}

def bit (S : Inputs D m) (v w : Wiring D m) (p : Scramble S) (a : S) : Bool :=
  decide (shuffle S w p a.val.1 a.val.2 = v a.val.1 a.val.2)

def tag (d : D) (i : slice S d) : S := ⟨(d,i.val),(mem_filter.mp i.property).2⟩

def adjust (b : S → Bool) : Scramble S :=
  fun d => (repair_exists (b ∘ tag d)).choose

def repaired (v w : Wiring D m) (p : Scramble S) : Scramble S × (S → Bool) :=
  (p * adjust (bit S v w p), bit S v w p)

theorem repaired_injective (v w : Wiring D m) :
    Function.Injective (repaired (S := S) v w) := by
  intro p q e
  obtain ⟨eq,h⟩ := Prod.mk.inj e
  rw [h] at eq
  exact mul_right_cancel eq

private theorem sh (w : Wiring D m) (p : Scramble S) (d : D) (i : slice S d) :
    shuffle S w p d i.val = w d (p d i).val := by
  simp [shuffle]

theorem repaired_avoids (h : Avoid S v w) (p : Scramble S) :
    Avoid S v (shuffle S w (repaired v w p).1) := by
  intro d j hj
  let i : slice S d := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let b := bit S v w p ∘ tag (S := S) d
  let q := adjust (bit S v w p) d
  have eq (a : slice S d) : b a ↔ w d (p d a).val = v d a.val := by
    change decide (shuffle S w p d a.val = v d a.val) = true ↔ _
    rw [decide_eq_true_eq, sh]
  have mv : (∀ a, b a → q a = a → ∀ k, k = a) ∧
      ∀ a, q a ≠ a → b a ∨ b (q a) := (repair_exists b).choose_spec
  change shuffle S w (repaired v w p).1 d i.val ≠ v d i.val
  rw [sh]
  change w d (p d (q i)).val ≠ v d i.val
  intro a
  by_cases he : q i = i
  · rw [he] at a
    rw [mv.1 i ((eq i).mpr a) he (p d i)] at a
    exact h d j hj a
  rcases mv.2 i he with hi|hi
  · exact he ((p d).injective (Subtype.ext ((w d).injective (a.trans ((eq i).mp hi).symm))))
  exact he (Subtype.ext ((v d).injective (((eq _).mp hi).symm.trans a)))

end IsingGraphCovers.Hidden
