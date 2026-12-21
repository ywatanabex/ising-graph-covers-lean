module
public import IsingGraphCovers.Paper01.PositiveGas

/-! The short-cycle contribution and two tails of a finite polymer gas.
These estimates require local activities only, with no global error input. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Polymer
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Circuit Hidden

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {m g D : ℕ} {w : Wiring E m}

/-- Local data for one lift. The relation N can be the closed neighbourhood
in its line graph. No mass estimate over polymers is assumed. -/
structure Local (G : Graph V E) (w : Wiring E m) (P : Gas (E × Fin m))
    (g D : ℕ) (x y : ℝ) where
  N : E × Fin m → Inputs E m
  deg : ∀ a, (N a).card ≤ D
  self : ∀ a, a ∈ N a
  conn : ∀ C ∈ P.atoms, Joined N C
  loop : ∀ C ∈ P.atoms, ∃ A ∈ circuits (G.lift w), A ⊆ C
  short : ∀ C ∈ P.atoms, C ∈ shortest (G.lift w) g → P.w C ≤ y
  weight : ∀ C ∈ P.atoms, P.w C ≤ x^C.card

omit [Fintype V] in
theorem gas_tail {P : Gas (E × Fin m)} {x y : ℝ} (L : Local G w P g D x y)
    (hg : ∀ C ∈ circuits (G.lift w), g ≤ C.card)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (low : (2:ℝ)^D*x ≤ 1/2) {R : ℕ}
    {F : Inputs E m} (hit : Hits F ((circuits (G.lift w)).filter fun A => A.card ≤ R)) :
    P.sum ≤ exp (((shortest (G.lift w) g).card:ℝ) * y +
      F.card * (2*((2:ℝ)^D*x)^(g+1)) +
      Fintype.card E * (m:ℝ) * (2*((2:ℝ)^D*x)^(R+1))) := by
  let S := P.atoms.filter fun C => C ∈ shortest (G.lift w) g
  let B := P.atoms.filter fun C => ¬ C ∈ shortest (G.lift w) g
  let M := B.filter fun C => C.card ≤ R
  let U := B.filter fun C => ¬ C.card ≤ R
  have a : ∑ C ∈ S, P.w C ≤ (shortest (G.lift w) g).card * y := by
    have sub : S ⊆ shortest (G.lift w) g := fun _ hc => (mem_filter.mp hc).2
    refine (Finset.sum_le_card_nsmul S P.w y (fun C hc =>
      L.short _ (mem_filter.mp hc).1 (sub hc))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hy
  have b : ∑ C ∈ M, P.w C ≤ F.card * (2*((2:ℝ)^D*x)^(g+1)) := by
    apply mass M F L.deg L.self hx low
    · intro C hc
      obtain ⟨h,ns⟩ := mem_filter.mp (mem_filter.mp hc).1
      obtain ⟨A,ha,sub⟩ := L.loop _ h
      refine ⟨L.conn _ h,?_,P.nn _ h,L.weight _ h⟩
      by_contra! hn
      have lt := hg _ ha
      have eq := Finset.eq_of_subset_of_card_le sub (by omega)
      subst C
      exact ns (mem_filter.mpr ⟨ha,by omega⟩)
    intro C hc
    obtain ⟨h,le⟩ := mem_filter.mp hc
    obtain ⟨A,ha,sub⟩ := L.loop _ (mem_filter.mp h).1
    obtain ⟨a,ha',hf⟩ := hit A (mem_filter.mpr ⟨ha,(Finset.card_le_card sub).trans le⟩)
    exact ⟨a,sub ha',hf⟩
  have c : ∑ C ∈ U, P.w C ≤ (univ : Inputs E m).card * (2*((2:ℝ)^D*x)^(R+1)) := by
    apply mass U univ L.deg L.self hx low
    · intro C hc
      obtain ⟨h,le⟩ := mem_filter.mp hc
      have h' := (mem_filter.mp h).1
      exact ⟨L.conn _ h',lt_of_not_ge le,P.nn _ h',L.weight _ h'⟩
    intro C hc
    obtain ⟨a,ha⟩ := (L.conn _ (mem_filter.mp (mem_filter.mp hc).1).1).1
    exact ⟨a,ha,Finset.mem_univ _⟩
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at c
  apply P.upper.trans
  rw [exp_le_exp,← sum_filter_add_sum_filter_not P.atoms
    (fun C => C ∈ shortest (G.lift w) g),← sum_filter_add_sum_filter_not B (fun C => C.card ≤ R),
    ← add_assoc]
  exact add_le_add (add_le_add a b) c

end IsingGraphCovers.Polymer
