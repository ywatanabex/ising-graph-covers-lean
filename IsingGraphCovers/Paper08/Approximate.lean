module

public import IsingGraphCovers.Paper08.Majority
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! Orbit counts for Propositions 5.8 and 5.9.

A permutation commuting with a finite group acts on the orbit space.
The free orbits give a factor equal to the group order in `compress`.
The averaging formula `card_twisted_fixed` applies to every orbit. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Approximate
open Finset MulAction

variable (K : Type) {Y : Type} [Group K] [MulAction K Y]

/-- A point with trivial stabiliser. -/
def Free (x : Y) : Prop := ∀ a : K, a • x = x → a = 1

variable {K}

theorem free_smul {x : Y} (hx : Free K x) (b : K) : Free K (b • x) := by
  intro a h
  have : (b⁻¹ * a * b) • x = x := by
    rw [mul_smul, mul_smul, h, inv_smul_smul]
  have h2 := hx _ this
  calc a = b * (b⁻¹ * a * b) * b⁻¹ := by group
    _ = 1 := by rw [h2]; group

/-- Permutations commuting with the action. -/
def Commutes (R : Equiv.Perm Y) : Prop := ∀ (a : K) x, R (a • x) = a • R x

/-- The orbit space. -/
abbrev Orbits (K Y : Type) [Group K] [MulAction K Y] := orbitRel.Quotient K Y

theorem orbit_mk_eq {x y : Y} :
    (Quotient.mk'' x : Orbits K Y) = Quotient.mk'' y ↔ ∃ a : K, a • y = x := by
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]

/-- The map induced on orbits by a commuting permutation. -/
def induced {R : Equiv.Perm Y} (hR : Commutes (K := K) R) : Orbits K Y → Orbits K Y :=
  Quotient.map' R fun x y h => by
    obtain ⟨a, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    rw [orbitRel_apply, hR]
    exact mem_orbit _ _

@[simp] theorem induced_mk {R : Equiv.Perm Y} (hR : Commutes (K := K) R) (x : Y) :
    induced hR (Quotient.mk'' x) = Quotient.mk'' (R x) := rfl

theorem Commutes.mul {R S : Equiv.Perm Y} (hR : Commutes (K := K) R) (hS : Commutes (K := K) S) :
    Commutes (K := K) (R * S) := fun a x => by
  simp only [Equiv.Perm.mul_apply]; rw [hS, hR]

/-- Relation words are evaluated on the orbit space by the induced maps. -/
theorem induced_mul {R S : Equiv.Perm Y} (hR : Commutes (K := K) R) (hS : Commutes (K := K) S) :
    induced (hR.mul hS) = induced hR ∘ induced hS := by
  funext ω
  induction ω using Quotient.inductionOn
  rfl

/-- A free orbit: one (equivalently every) representative is free. -/
def FreeOrbit (ω : Orbits K Y) : Prop := ∃ x, Quotient.mk'' x = ω ∧ Free K x

theorem freeOrbit_mk {x : Y} : FreeOrbit (Quotient.mk'' x : Orbits K Y) ↔ Free K x := by
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain ⟨a, rfl⟩ := orbit_mk_eq.mp hy.symm
    exact free_smul hf a
  · exact fun h => ⟨x, rfl, h⟩

/-- A commuting permutation maps free orbits to free orbits. -/
theorem induced_free {R : Equiv.Perm Y} (hR : Commutes (K := K) R) {ω : Orbits K Y}
    (hω : FreeOrbit ω) : FreeOrbit (induced hR ω) := by
  obtain ⟨x, rfl, hx⟩ := hω
  refine freeOrbit_mk.mpr fun a h => hx a ?_
  apply R.injective
  rw [hR, h]

variable [Fintype K] [Fintype Y]
open scoped Classical

/-- A free orbit has exactly `|K|` points. -/
theorem card_free_fiber {x : Y} (hx : Free K x) :
    (univ.filter fun y : Y => (Quotient.mk'' y : Orbits K Y) = Quotient.mk'' x).card =
      Fintype.card K := by
  have : (univ.filter fun y : Y => (Quotient.mk'' y : Orbits K Y) = Quotient.mk'' x) =
      univ.image fun a : K => a • x := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact orbit_mk_eq
  rw [this, card_image_of_injective, card_univ]
  intro a b h
  have : (b⁻¹ * a) • x = x := by
    change (fun a : K => a • x) a = (fun a : K => a • x) b at h
    simp only at h
    rw [mul_smul, h, inv_smul_smul]
  have := hx _ this
  rwa [inv_mul_eq_one, eq_comm] at this

/-- Each free orbit moved by the induced map
contributes `|K|` points moved by `R`. -/
theorem compress {R : Equiv.Perm Y} (hR : Commutes (K := K) R) :
    Fintype.card K * (univ.filter fun ω : Orbits K Y =>
        FreeOrbit ω ∧ induced hR ω ≠ ω).card ≤
      (univ.filter fun x : Y => R x ≠ x).card := by
  set T := univ.filter fun ω : Orbits K Y => FreeOrbit ω ∧ induced hR ω ≠ ω
  set s := univ.filter fun x : Y =>
    FreeOrbit (Quotient.mk'' x : Orbits K Y) ∧ induced hR (Quotient.mk'' x) ≠ Quotient.mk'' x
  have h1 : s.card = Fintype.card K * T.card := by
    rw [card_eq_sum_card_fiberwise (f := fun x : Y => (Quotient.mk'' x : Orbits K Y)) (t := T)]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun ω hω => ?_
      obtain ⟨⟨x, rfl, hx⟩, -⟩ := (mem_filter.mp hω).2
      rw [← card_free_fiber hx]
      congr 1
      ext y
      simp only [s, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hy
      rw [hy]
      exact (mem_filter.mp hω).2
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  rw [← h1]
  apply card_le_card
  intro x hx
  simp only [s, mem_filter, mem_univ, true_and] at hx ⊢
  intro h
  apply hx.2
  rw [induced_mk, h]

/-- Averaging the fixed points of `a • R` over `K` counts exactly the
orbits preserved by `R`, `Σ_a #{x : a • R x = x} = |K| · #{ω : R̄ ω = ω}`. No
freeness is assumed. -/
theorem card_twisted_fixed {R : Equiv.Perm Y} (hR : Commutes (K := K) R) :
    ∑ a : K, (univ.filter fun x : Y => a • R x = x).card =
      Fintype.card K * (univ.filter fun ω : Orbits K Y => induced hR ω = ω).card := by
  have swap : ∑ a : K, (univ.filter fun x : Y => a • R x = x).card =
      ∑ x : Y, (univ.filter fun a : K => a • R x = x).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap, ← sum_fiberwise univ (fun x : Y => (Quotient.mk'' x : Orbits K Y))]
  rw [card_filter, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  obtain ⟨x0, rfl⟩ := Quotient.mk''_surjective ω
  split
  · next hfix =>
    rw [mul_one]
    obtain ⟨d0, hd0⟩ := orbit_mk_eq.mp hfix.symm
    -- each fibre term equals the number of `b` with `b • x0 = x`
    have term (x : Y) (hx : (Quotient.mk'' x : Orbits K Y) = Quotient.mk'' x0) :
        (univ.filter fun a : K => a • R x = x).card =
          (univ.filter fun b : K => b • x0 = x).card := by
      obtain ⟨c, rfl⟩ := orbit_mk_eq.mp hx
      have h1 : R x0 = d0⁻¹ • x0 := by rw [eq_inv_smul_iff, hd0]
      have hRx : R (c • x0) = (c * d0⁻¹) • x0 := by rw [hR, h1, mul_smul]
      apply card_bij' (fun a _ => a * (c * d0⁻¹)) (fun b _ => b * (c * d0⁻¹)⁻¹)
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        rw [mul_smul, ← hRx, ha]
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        rw [hRx, ← mul_smul, inv_mul_cancel_right, hb]
      · intros; group
      · intros; group
    rw [sum_congr rfl fun x hx => term x (mem_filter.mp hx).2]
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun b : K => b • x0)
      (t := univ.filter fun x : Y => (Quotient.mk'' x : Orbits K Y) = Quotient.mk'' x0)]
    intro b _
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    exact (orbit_mk_eq (K := K) (x := b • x0) (y := x0)).mpr ⟨b, rfl⟩
  · next hne =>
    rw [mul_zero]
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    intro a _ ha
    apply hne
    have hx := (mem_filter.mp hx).2
    rw [← hx, induced_mk]
    exact orbit_mk_eq.mpr ⟨a⁻¹, by rw [inv_smul_eq_iff, ha]⟩

end IsingGraphCovers.Approximate
