module

public import IsingGraphCovers.Paper08.Swap
public import IsingGraphCovers.Common.Returns
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Simple

/-! Relators are traversed in the same order as walks in a labelled cover. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVIII
open Approximate Stabilize Finset
open scoped Classical
variable {S X : Type} {M : ℕ}

def word : List (S × Bool) → FreeGroup S
  | [] => 1
  | (s,b) :: w => word w * (if b then (FreeGroup.of s)⁻¹ else FreeGroup.of s)

def relators (R : Relations S) := {r | ∃ w ∈ R, word w = r}

theorem lift_word (T : Tuple S X) (w : List (S × Bool)) :
    FreeGroup.lift T (word w) = evalWord T w := by
  induction w with
  | nil => simp [word, evalWord]
  | cons a w ih =>
    obtain ⟨s,b⟩ := a
    cases b <;> simp [word, evalWord, ih]

variable (R : Relations S)

theorem wiring_common (T : Wiring S M) : f T = Wiring.commonFixed T := by
  unfold f Wiring.commonFixed
  congr 1

theorem wiring_cost (T : Wiring S M) :
    H R T = Wiring.defects T R + Wiring.commonFixed T := by
  have hw (w : List (S × Bool)) : evalWord T w = Wiring.follow T w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [evalWord, Wiring.follow, ih]
  have hd : D R T = Wiring.defects T R := by
    induction R with
    | nil => simp [D, failures, Wiring.defects]
    | cons w R ih =>
      simp only [D, failures, Wiring.defects, List.map_cons, List.sum_cons, sum_add_distrib] at *
      rw [ih, hw]
      simp [Wiring.moved, card_filter]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp_all
  have hf := wiring_common T
  rw [H_eq, hd, hf]

variable [Infinite (PresentedGroup (relators R))] [IsSimpleGroup (PresentedGroup (relators R))]

/-- An exact tuple factors through the presentation. Its kernel cannot be trivial. -/
theorem trivial_of_simple : TrivialFinite R := by
  intro Y _ T ht y s
  have hr : ∀ r ∈ relators R, FreeGroup.lift T r = 1 := by
    rintro _ ⟨w,hw,rfl⟩
    rw [lift_word]
    ext z
    exact ht w hw z
  let φ := PresentedGroup.toGroup hr
  have hz : φ = 1 := by
    rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with he | he
    · exact False.elim (Infinite.not_finite (Finite.of_injective φ (φ.ker_eq_bot_iff.mp he)))
    · exact MonoidHom.ker_eq_top_iff.mp he
  have he : φ (PresentedGroup.of s) = T s := PresentedGroup.toGroup.of hr
  rw [← he, hz]
  rfl

theorem proposition58 {K : Type} [Group K] [Fintype K] [MulAction K X] [Fintype X]
    {B : Tuple S X} (hb : ∀ s, Commutes (K := K) (B s)) {Y : Type} [Fintype Y] (T : Tuple S Y) (P : ℕ)
    (hr : H R B ≤ P * H R T) :
    Fintype.card K * H R (freeTuple hb) + H R (otherTuple hb) ≤ P * H R T :=
  (compression hb (trivial_of_simple R)).trans hr

theorem wiring_swap {K : Type} [Group K] [Fintype K] {s : S} {C : ℕ}
    (h : SwapInput R s K C) (T : Wiring S M) :
    Wiring.fixed T [(s,false)] ≤ Wiring.commonFixed T + 4 * C * Wiring.defects T R := by
  have he : fixed (T s) = Wiring.fixed T [(s,false)] := by
    unfold fixed Wiring.fixed
    congr 1
    ext
    simp [Wiring.follow]
  have hf := wiring_common T
  have eq := wiring_cost R T
  rw [H_eq, hf] at eq
  rw [← he, ← hf, ← Nat.add_right_cancel eq]
  exact proposition59 (trivial_of_simple R) h T

end IsingGraphCovers.PaperVIII
