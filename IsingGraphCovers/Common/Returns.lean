module
public import IsingGraphCovers.Common.Graph

/-! Finite observations for faces, marked actions and short cycles.
Relation lists may repeat a word. Violations count pairs (word, sheet). -/
@[expose] public section
namespace IsingGraphCovers.Wiring
open Finset
variable {E : Type} {M : ℕ}
abbrev Word (E : Type) := List (E × Bool)
def fixed (w : Wiring E M) (u : Word E) :=
  (univ.filter fun i => follow w u i = i).card
def moved (w : Wiring E M) (u : Word E) :=
  (univ.filter fun i => follow w u i ≠ i).card
def defects (w : Wiring E M) (rels : List (Word E)) :=
  (rels.map (moved w)).sum
open scoped Classical in
noncomputable def commonFixed (w : Wiring E M) :=
  (univ.filter fun i => ∀ e, w e i = i).card

theorem fixed_add_moved (w : Wiring E M) (u : Word E) : fixed w u + moved w u = M := by
  simpa [fixed, moved, ne_eq] using
    card_filter_add_card_filter_not (s := univ) (fun i => follow w u i = i)

theorem moved_append_le (w : Wiring E M) (u v : Word E) :
    moved w (u ++ v) ≤ moved w u + moved w v := by
  unfold moved
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, mem_union, follow_append, Equiv.Perm.mul_apply] at *
  by_cases h : follow w u i = i
  · exact Or.inr (by rwa [h] at hi)
  · exact Or.inl h

/-- Evaluations with cyclically shifted starting letters have the same trace. -/
theorem fixed_rotate (w : Wiring E M) (u v : Word E) :
    fixed w (u ++ v) = fixed w (v ++ u) := by
  unfold fixed
  apply card_bij' (fun i _ => follow w u i) (fun i _ => (follow w u).symm i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, follow_append, Equiv.Perm.mul_apply] at *
    rw [hi]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, follow_append, Equiv.Perm.mul_apply] at *
    apply (follow w u).injective
    simpa using hi
  · intros; simp
  · intros; simp

/-- Adding relators with known expression as concatenations costs at most
the sum of the errors. This statement has no soficity premise. -/
theorem moved_flatten_le (w : Wiring E M) (rels : List (Word E)) :
    moved w rels.flatten ≤ defects w rels := by
  induction rels with
  | nil => simp [moved, follow, defects]
  | cons u r ih =>
    rw [List.flatten_cons]
    exact (moved_append_le w u _).trans (by simpa [defects] using Nat.add_le_add_left ih (moved w u))

end IsingGraphCovers.Wiring
