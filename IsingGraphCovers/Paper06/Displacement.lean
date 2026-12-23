module

public import IsingGraphCovers.Paper03.LeeYang
public import IsingGraphCovers.Paper03.Switch
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv

/-! Finite identities for the response of field zeros to a single switch.

* `fieldZeros_prod`: for any real couplings, the product of the field zeros
  (with multiplicity) is `(-1)^|V|`, since the activity polynomial is monic
  with constant coefficient one.
* `switch_fieldZeros_card`, `switch_fieldZeros_prod`: a switch keeps the
  number of zeros (`|V| M`) and their product. The number of ranks stays fixed.
* `simple_zero_velocity`: the first-order displacement of a simple zero along
  a differentiable branch of zeros of `P + t Q` is `-Q(z₀)/P'(z₀)`.
  `switch_zero_velocity` applies it to the segment from the activity
  polynomial of `H = G.lift w` to that of the switched cover. The existence of
  the branch (implicit function theorem) is a hypothesis. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Polynomial
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)

private theorem activity_monic' (J : E → ℝ) : (G.activity J).Monic := by
  unfold Monic leadingCoeff
  rw [G.activity_degree J]
  simpa using G.activity_endpoint J true

/-- The product of the field zeros is `(-1)^|V|`, for any real
couplings. -/
theorem fieldZeros_prod (J : E → ℝ) :
    (G.fieldZeros J).prod = (-1) ^ Fintype.card V := by
  have h := (IsAlgClosed.splits (G.activity J)).coeff_zero_eq_prod_roots_of_monic
    (activity_monic' G J)
  have h0 : (G.activity J).coeff 0 = 1 := by simpa using G.activity_endpoint J false
  rw [h0, G.activity_degree J] at h
  unfold fieldZeros
  have hu : ((-1 : ℂ) ^ Fintype.card V) * (-1) ^ Fintype.card V = 1 := by
    rw [← mul_pow]; simp
  calc (G.activity J).roots.prod
      = ((-1 : ℂ) ^ Fintype.card V * (-1) ^ Fintype.card V) * (G.activity J).roots.prod := by
        rw [hu, one_mul]
    _ = (-1) ^ Fintype.card V := by rw [mul_assoc, ← h, mul_one]

variable [DecidableEq E] {M : ℕ}

/-- A switch keeps the number of field zeros, `|V| M`. -/
theorem switch_fieldZeros_card (J : E → ℝ) (w : Wiring E M) (e : E) (i j : Fin M) :
    ((G.lift (Wiring.switch w e i j)).fieldZeros fun a => J a.1).card =
      ((G.lift w).fieldZeros fun a => J a.1).card := by
  rw [fieldZeros_card, fieldZeros_card]

/-- A switch keeps the product of the field zeros. -/
theorem switch_fieldZeros_prod (J : E → ℝ) (w : Wiring E M) (e : E) (i j : Fin M) :
    ((G.lift (Wiring.switch w e i j)).fieldZeros fun a => J a.1).prod =
      ((G.lift w).fieldZeros fun a => J a.1).prod := by
  rw [fieldZeros_prod, fieldZeros_prod]

end IsingGraphCovers.Graph

namespace IsingGraphCovers.Displacement
open Polynomial Filter Topology

/-- First-order displacement of a simple zero. If
`z(t)` is a zero of `P + t Q` for all real `t` near `0`, differentiable at `0`
with `z 0 = z₀`, and `P'(z₀) ≠ 0`, then `z'(0) = -Q(z₀)/P'(z₀)`. -/
theorem simple_zero_velocity (P Q : ℂ[X]) {z : ℝ → ℂ} {v : ℂ} (hz : HasDerivAt z v 0)
    (hroot : ∀ᶠ t in 𝓝 (0 : ℝ), P.eval (z t) + (t : ℂ) * Q.eval (z t) = 0)
    (hsimple : P.derivative.eval (z 0) ≠ 0) :
    v = -Q.eval (z 0) / P.derivative.eval (z 0) := by
  have hP : HasDerivAt (fun t => P.eval (z t)) (P.derivative.eval (z 0) * v) 0 :=
    (P.hasDerivAt (z 0)).comp 0 hz
  have hQ : HasDerivAt (fun t => Q.eval (z t)) (Q.derivative.eval (z 0) * v) 0 :=
    (Q.hasDerivAt (z 0)).comp 0 hz
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hf := hP.add (hid.mul hQ)
  have h0 : HasDerivAt (fun t => P.eval (z t) + (t : ℂ) * Q.eval (z t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hroot
  have := hf.unique h0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, one_mul] at this
  field_simp
  linear_combination this

/-- Along the segment `(1 - t) P_H + t P_{H'}` from the activity
polynomial of `H = G.lift w` to that of the switched cover `H'`, a simple zero
`z₀` of `P_H` moves with initial velocity `-P_{H'}(z₀)/P_H'(z₀)`. -/
theorem switch_zero_velocity {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {M : ℕ} (G : Graph V E) (J : E → ℝ) (w : Wiring E M) (e : E)
    (i j : Fin M) {z : ℝ → ℂ} {v : ℂ} (hz : HasDerivAt z v 0)
    (hroot : ∀ᶠ t : ℝ in 𝓝 0,
      (1 - (t : ℂ)) * ((G.lift w).activity fun a => J a.1).eval (z t) +
        (t : ℂ) * ((G.lift (Wiring.switch w e i j)).activity fun a => J a.1).eval (z t) = 0)
    (hzero : ((G.lift w).activity fun a => J a.1).eval (z 0) = 0)
    (hsimple : ((G.lift w).activity fun a => J a.1).derivative.eval (z 0) ≠ 0) :
    v = -((G.lift (Wiring.switch w e i j)).activity fun a => J a.1).eval (z 0) /
      ((G.lift w).activity fun a => J a.1).derivative.eval (z 0) := by
  set P := (G.lift w).activity fun a => J a.1
  set P' := (G.lift (Wiring.switch w e i j)).activity fun a => J a.1
  have h := simple_zero_velocity P (P' - P) hz
    (hroot.mono fun t ht => by
      show P.eval (z t) + (t : ℂ) * (P' - P).eval (z t) = 0
      rw [eval_sub]; linear_combination ht) hsimple
  rw [h, eval_sub, hzero, sub_zero]

end IsingGraphCovers.Displacement
