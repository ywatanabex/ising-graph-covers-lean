module
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-! Part II, flat torus coordinates. Count commuting permutations with
labels, including the empty pair at degree zero. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Surfaces
open Equiv Perm Multiset

variable {α : Type} [Fintype α] [DecidableEq α]

theorem partition_onto : Function.Surjective (partition (α := α)) := by
  intro p
  let M := p.parts.filter (fun n => 2 ≤ n)
  let U := p.parts.filter (fun n => ¬2 ≤ n)
  have split : M + U = p.parts := filter_add_not _ _
  have hu : U = replicate U.card 1 := eq_replicate_card.mpr (by
    intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    have := p.parts_pos h
    omega)
  have total : M.sum + U.card = Fintype.card α := by
    have eq := congrArg Multiset.sum split
    have h1 : U.sum = U.card := by rw [hu]; simp
    rwa [Multiset.sum_add,h1,p.parts_sum] at eq
  obtain ⟨σ,hs⟩ := (exists_with_cycleType_iff α (m := M)).mpr
    ⟨by omega,fun _ h => (mem_filter.mp h).2⟩
  refine ⟨σ,Nat.Partition.ext ?_⟩
  rw [parts_partition,← sum_cycleType,hs,← split,show Fintype.card α - M.sum = U.card by omega]
  exact congrArg (M + ·) hu.symm

def classPartition : ConjClasses (Perm α) ≃ Nat.Partition (Fintype.card α) :=
  Equiv.ofBijective
    (Quotient.lift partition fun _ _ h => partition_eq_of_isConj.mp h) (by
      constructor
      · intro a b
        obtain ⟨σ,rfl⟩ := ConjClasses.mk_surjective a
        obtain ⟨ρ,rfl⟩ := ConjClasses.mk_surjective b
        exact fun e => ConjClasses.mk_eq_mk_iff_isConj.mpr (partition_eq_of_isConj.mpr e)
      intro p
      obtain ⟨σ,h⟩ := partition_onto p
      exact ⟨ConjClasses.mk σ,h⟩)

theorem flat_pairs (m : ℕ) :
    Nat.card {p : Perm (Fin m) × Perm (Fin m) // Commute p.1 p.2} =
      Nat.card (Nat.Partition m) * m.factorial := by
  rw [card_comm_eq_card_conjClasses_mul_card,
    Nat.card_congr (classPartition (α := Fin m)),Nat.card_eq_fintype_card (α := Perm (Fin m)),
    Fintype.card_perm,Fintype.card_fin]

end IsingGraphCovers.Surfaces
