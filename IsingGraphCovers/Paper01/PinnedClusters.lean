module
public import IsingGraphCovers.Paper01.PositiveGas
public import IsingGraphCovers.Paper01.LowTemperature

/-! A finite probability law of the clusters meeting a pinned set. Its Laplace
transform controls the cost of imposing the reference spin on that set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Polymer

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each outcome lists only clusters meeting pins, with no repetitions. -/
structure Clusters (V : Type) [Fintype V] [DecidableEq V] where
  pins : Finset V
  atoms : Finset (Finset V)
  outcome : Finset (Finset (Finset V))
  p : Finset (Finset V) → ℝ
  nn : ∀ X ∈ outcome, 0 ≤ p X
  total : ∑ X ∈ outcome, p X = 1
  sub : ∀ X ∈ outcome, X ⊆ atoms
  separate : ∀ X ∈ outcome, (X : Set (Finset V)).PairwiseDisjoint id
  hit : ∀ C ∈ atoms, ∃ a ∈ C, a ∈ pins

namespace Clusters
variable (A : Clusters V)

def prob (C : Finset V) := ∑ X ∈ A.outcome, if C ∈ X then A.p X else 0
def average := ∑ X ∈ A.outcome, A.p X * X.card
def laplace := ∑ X ∈ A.outcome, A.p X * exp (-(X.card:ℝ))

theorem jensen : exp (-A.average) ≤ A.laplace := by
  have h : 1 ≤ exp A.average * A.laplace := by
    unfold laplace
    rw [Finset.mul_sum]
    calc
      1 = ∑ X ∈ A.outcome, A.p X * (A.average-X.card+1) := by
        simp only [mul_add,mul_one,mul_sub,sum_add_distrib,sum_sub_distrib,
          ← Finset.sum_mul,A.total,one_mul]
        unfold average
        ring
      _ ≤ _ := by
        refine sum_le_sum fun X h => ?_
        rw [mul_left_comm,← exp_add,← sub_eq_add_neg]
        exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (A.nn _ h)
  rwa [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm]

theorem nonneg (C : Finset V) : 0 ≤ A.prob C :=
  sum_nonneg fun X h => by split; exact A.nn X h; exact le_rfl

theorem integral (f : Finset V → ℝ) :
    ∑ C ∈ A.atoms, A.prob C * f C =
      ∑ X ∈ A.outcome, A.p X * ∑ C ∈ X, f C := by
  simp only [prob, Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun X hX => ?_
  rw [← sum_filter, show A.atoms.filter (· ∈ X) = X by
    ext C; exact mem_filter.trans (and_iff_right_of_imp (fun h => A.sub X hX h)),Finset.mul_sum]

theorem first : ∑ C ∈ A.atoms, A.prob C = A.average := by
  simpa [average] using A.integral (fun _ => 1)

theorem volume (F : Finset V) :
    ∑ C ∈ A.atoms, A.prob C * (C ∩ F).card ≤ F.card := by
  rw [A.integral (fun C => ((C ∩ F).card:ℝ))]
  calc
    _ ≤ ∑ X ∈ A.outcome, A.p X * F.card := by
      refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_left ?_ (A.nn _ hX)
      have dis : (X : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ F) := by
        intro a ha b hb hn
        exact (A.separate X hX ha hb hn).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
      have bound : ∑ C ∈ X, (C ∩ F).card ≤ F.card := by
        rw [← Finset.card_biUnion dis]
        apply Finset.card_le_card
        intro a ha
        obtain ⟨C,_,hC⟩ := mem_biUnion.mp ha
        exact (Finset.mem_inter.mp hC).2
      exact_mod_cast bound
    _ = _ := by rw [← Finset.sum_mul,A.total,one_mul]

end Clusters
end IsingGraphCovers.Cold
