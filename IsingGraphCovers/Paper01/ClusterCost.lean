module
public import IsingGraphCovers.Paper01.PinnedClusters

/-! Deterministic volume bounds for pin-rich and very large clusters, and a
summable estimate for clusters with many closed boundary edges. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Polymer

variable {V : Type} [Fintype V] [DecidableEq V]

namespace Clusters
variable (A : Clusters V)

structure Data (D K R : ℕ) (γ c L : ℝ) where
  N : V → Finset V
  self : ∀ v, v ∈ N v
  degree : ∀ v, (N v).card ≤ D
  joined : ∀ C ∈ A.atoms, Polymer.Joined N C
  cut : Finset V → ℕ
  closed : ∀ C ∈ A.atoms, A.prob C ≤ exp (-L*cut C)
  small : ∀ C ∈ A.atoms, C.card < K → 1 ≤ cut C
  expand : ∀ C ∈ A.atoms, (C.card:ℝ) ≤ exp (c*R) →
    2*γ*C.card ≤ (cut C:ℝ) + (C ∩ A.pins).card

variable {A} {D K R : ℕ} {γ c L : ℝ}

theorem Data.bound (H : Data A D K R γ c L) {x u : ℝ}
    (hu : 0 < u) (hg : 0 < γ) (hk : 1 ≤ u*(γ*K))
    (hx : 0 < x) (hx1 : x ≤ 1) (hL : (K + 1/γ)*(-log x) ≤ L)
    (hD : (2:ℝ)^D*x ≤ 1/2) :
    A.average ≤ (2*((2:ℝ)^D*x)+u)*A.pins.card + Fintype.card V * exp (-c*R) := by
  let rare (C : Finset V) := C.card < K ∨ γ*C.card ≤ H.cut C
  let B := A.atoms.filter rare
  have weight (C : Finset V) (hc : C ∈ B) :
      A.prob C ≤ x^C.card := by
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    have size : (C.card:ℝ) ≤ (K+1/γ)*H.cut C := by
      rw [add_mul,one_div,inv_mul_eq_div]
      rcases he with h|h
      · have h1 : (1:ℝ) ≤ H.cut C := by exact_mod_cast H.small C hc h
        exact le_add_of_le_of_nonneg ((show (C.card:ℝ) ≤ K by exact_mod_cast h.le).trans
          (le_mul_of_one_le_right (by positivity) h1)) (by positivity)
      exact le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ hg).mpr (by linarith))
    apply (H.closed C hc).trans
    rw [← exp_log hx,← exp_natCast_mul,exp_le_exp]
    have hn := log_nonpos hx.le hx1
    linarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) (H.cut C)),
      mul_le_mul_of_nonneg_right size (neg_nonneg.mpr hn)]
  have m : ∑ C ∈ B, A.prob C ≤ A.pins.card * (2*((2:ℝ)^D*x)) := by
    simpa only [pow_one] using Polymer.mass B A.pins H.degree H.self (W := A.prob) (k := 1)
      hx.le hD (fun C h => ⟨H.joined _ (mem_filter.mp h).1,card_pos.mpr
        (H.joined _ (mem_filter.mp h).1).1,A.nonneg _,weight C h⟩)
      (fun C h => A.hit C (mem_filter.mp h).1)
  have v : ∑ C ∈ A.atoms, A.prob C * C.card ≤ Fintype.card V := by
    simpa using A.volume univ
  have point (C) (hc : C ∈ A.atoms) :
      A.prob C ≤ (if rare C then A.prob C else 0) + u*(A.prob C * (C ∩ A.pins).card)
        + exp (-c*R)*(A.prob C*C.card) := by
    have nn := A.nonneg C
    split
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    next hn =>
      rw [zero_add]
      unfold rare at hn
      push Not at hn
      rcases le_total (C.card:ℝ) (exp (c*R)) with h|h
      · have b := H.expand C hc h
        have f : γ*K ≤ ((C ∩ A.pins).card:ℝ) := by
          linarith [hn.2,mul_le_mul_of_nonneg_left
            (show (K:ℝ) ≤ C.card by exact_mod_cast hn.1) hg.le]
        apply le_add_of_le_of_nonneg _ (by positivity)
        rw [mul_left_comm]
        exact le_mul_of_one_le_right nn (hk.trans (mul_le_mul_of_nonneg_left f hu.le))
      apply le_add_of_nonneg_of_le (by positivity)
      rw [mul_left_comm,neg_mul,exp_neg,inv_mul_eq_div]
      exact le_mul_of_one_le_right nn ((one_le_div (exp_pos _)).mpr h)
  rw [← A.first]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← Finset.mul_sum,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (A.volume A.pins) hu.le,
    mul_le_mul_of_nonneg_left v (exp_pos (-c*R)).le]

end Clusters
end IsingGraphCovers.Cold
