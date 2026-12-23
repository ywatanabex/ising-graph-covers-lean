module

public import IsingGraphCovers.Common.DoubleCover
public import IsingGraphCovers.Paper03.LeeYang

/-! The partition function at complex couplings and complex vertex fields.

`Graph.ZC J h` is the finite spin sum `Σ_s exp (Σ_e J_e s s' + Σ_v h_v s_v)`
with `J : E → ℂ`, `h : V → ℂ`; `ZC_ofReal` identifies it with `Graph.Z` at
real arguments.

* `bipartite_gaugeC`: for a proper two-colouring, reversing all couplings is
  the same as alternating the field, for complex couplings and fields.
* `ZC_neg_field`: the global spin flip, `Z(J, -h) = Z(J, h)`.
* `conj_ZC`, `ZC_neg_conj`: for real couplings, `Z(J, -h̄) = conj Z(J, h)`;
  hence `Z` is real on the imaginary axis (`ZC_imag_real`). Section 7 uses
  this symmetry in the analysis of the imaginary zeros.
* `eval_activityC`: for every complex uniform field
  `P(e^{2h}) = e^{|V| h - Σ_e J_e} Z(J, h)`; `activity_eval_circle` is the
  case `h = iθ`, and `activity_root_iff` says the zeros of the activity
  polynomial on the unit circle are the zeros of `Z` on the imaginary axis.
* Covers of the bipartite double cover: `antiferro_gaugeC` (antiferromagnet in
  a complex field = ferromagnet in the alternating complex field) and
  `coverZC_compose` (same complex `Z` as the corresponding `2M`-sheeted
  cover of `G`).

The asymptotic analysis of switches and cuts in Sections 6 and 7 lies
outside this module. -/

@[expose] public noncomputable section
namespace IsingGraphCovers
open Complex

variable {V E : Type}

namespace Graph
variable (G : Graph V E) [Fintype V] [Fintype E]

/-- Interaction energy at complex couplings. -/
def interactionC (J : E → ℂ) (s : Spin V) : ℂ :=
  ∑ e, J e * (sign (s (G.src e)) : ℂ) * (sign (s (G.dst e)) : ℂ)

variable [DecidableEq V]

/-- Partition function at complex couplings and complex vertex fields. -/
def ZC (J : E → ℂ) (h : V → ℂ) : ℂ :=
  ∑ s : Spin V, exp (G.interactionC J s + ∑ v, h v * (sign (s v) : ℂ))

/-- At real couplings and fields `ZC` is `Z`. -/
theorem ZC_ofReal (J : E → ℝ) (h : V → ℝ) :
    G.ZC (fun e => (J e : ℂ)) (fun v => (h v : ℂ)) = (G.Z J h : ℂ) := by
  unfold ZC Z interactionC interaction
  push_cast
  rfl

/-- **Alternating-field identity at complex couplings and fields** (complex
form of `Graph.bipartite_gauge`). -/
theorem bipartite_gaugeC (J : E → ℂ) (h : V → ℂ) (c : V → Bool)
    (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) :
    G.ZC (fun e => -J e) h = G.ZC J (fun v => (if c v then -1 else 1) * h v) := by
  classical
  unfold ZC interactionC
  apply Fintype.sum_equiv (flip c)
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    rw [sign_flip, sign_flip]
    have he := hc e
    push_cast
    cases h₁ : c (G.src e) <;> cases h₂ : c (G.dst e) <;>
      simp [h₁, h₂] at he ⊢
  · apply Finset.sum_congr rfl
    intro v _
    rw [sign_flip]
    push_cast
    by_cases hcv : c v = true <;> simp [hcv]

/-- Global spin flip: `Z(J, -h) = Z(J, h)` for complex couplings and fields. -/
theorem ZC_neg_field (J : E → ℂ) (h : V → ℂ) : G.ZC J (fun v => -h v) = G.ZC J h := by
  unfold ZC interactionC
  apply Fintype.sum_equiv (flip fun _ => true)
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    rw [sign_flip, sign_flip]
    push_cast
    simp
  · apply Finset.sum_congr rfl
    intro v _
    rw [sign_flip]
    push_cast
    simp

/-- Complex conjugation acts on the couplings and the field. -/
theorem conj_ZC (J : E → ℂ) (h : V → ℂ) :
    (starRingEnd ℂ) (G.ZC J h) =
      G.ZC (fun e => (starRingEnd ℂ) (J e)) (fun v => (starRingEnd ℂ) (h v)) := by
  unfold ZC interactionC
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Complex.exp_conj, map_add, map_sum, map_sum]
  simp only [map_mul, Complex.conj_ofReal]

/-- **`Z(J, -h̄) = conj Z(J, h)` at real couplings**. -/
theorem ZC_neg_conj (J : E → ℝ) (h : V → ℂ) :
    G.ZC (fun e => (J e : ℂ)) (fun v => -(starRingEnd ℂ) (h v)) =
      (starRingEnd ℂ) (G.ZC (fun e => (J e : ℂ)) h) := by
  rw [ZC_neg_field, conj_ZC]
  simp only [Complex.conj_ofReal]

/-- At real couplings the partition function is real on the imaginary axis of
site fields: `Z(J, iθ)` is fixed by complex conjugation. -/
theorem ZC_imag_real (J : E → ℝ) (θ : V → ℝ) :
    (starRingEnd ℂ) (G.ZC (fun e => (J e : ℂ)) (fun v => (θ v : ℂ) * I)) =
      G.ZC (fun e => (J e : ℂ)) (fun v => (θ v : ℂ) * I) := by
  rw [← ZC_neg_conj]
  congr 1
  funext v
  simp [Complex.conj_ofReal]

/-! ### The activity polynomial at complex fields -/

omit [Fintype V] [DecidableEq V] in
theorem interactionC_cut (J : E → ℝ) (s : Spin V) :
    G.interactionC (fun e => (J e : ℂ)) s = ((∑ e, J e) - 2 * G.cutWeight J s : ℝ) := by
  rw [← G.interaction_cut]
  unfold interactionC interaction
  push_cast
  rfl

omit [DecidableEq V] in
theorem field_plusC (h : ℂ) (s : Spin V) :
    (∑ v, h * (sign (s v) : ℂ)) = (plus s : ℂ) * (2*h) - (Fintype.card V : ℂ) * h := by
  have one (v : V) : h * (sign (s v) : ℂ) =
      (if s v = true then (1 : ℂ) else 0) * (2*h) - h := by
    cases s v <;> simp [sign]
    ring
  simp_rw [one]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole]
  simp [plus]

/-- **Complex-field evaluation**: for every complex
uniform field `h` and real couplings,
`P(e^{2h}) = e^{|V| h - Σ_e J_e} Z(J, h)`. -/
theorem eval_activityC (J : E → ℝ) (h : ℂ) :
    (G.activity J).eval (exp (2*h)) =
      exp ((Fintype.card V : ℂ) * h - ∑ e, (J e : ℂ)) *
        G.ZC (fun e => (J e : ℂ)) (fun _ => h) := by
  unfold activity ZC
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_natCast_mul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    G.interactionC_cut, field_plusC]
  congr 1
  push_cast
  ring

/-- The case `h = iθ`: `P(e^{2iθ}) = e^{i|V|θ - Σ_e J_e} Z(J, iθ)`. -/
theorem activity_eval_circle (J : E → ℝ) (θ : ℝ) :
    (G.activity J).eval (exp (2 * θ * I)) =
      exp ((Fintype.card V : ℂ) * (θ * I) - ∑ e, (J e : ℂ)) *
        G.ZC (fun e => (J e : ℂ)) (fun _ => θ * I) := by
  rw [← G.eval_activityC J (θ * I), mul_assoc]

/-- Zeros of the activity polynomial on the unit circle are exactly the
zeros of `Z` on the imaginary field axis. -/
theorem activity_root_iff (J : E → ℝ) (θ : ℝ) :
    (G.activity J).IsRoot (exp (2 * θ * I)) ↔
      G.ZC (fun e => (J e : ℂ)) (fun _ => θ * I) = 0 := by
  rw [Polynomial.IsRoot, activity_eval_circle, mul_eq_zero]
  simp [Complex.exp_ne_zero]

/-- Isomorphisms keeping edge IDs and orientations preserve `ZC`
(complex form of `DoubleCover.Z_iso`). -/
theorem ZC_iso {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [Fintype E₁] [DecidableEq V₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂) (hs : ∀ e, G₂.src (ψ e) = φ (G₁.src e))
    (hd : ∀ e, G₂.dst (ψ e) = φ (G₁.dst e)) (J : E₂ → ℂ) (h : V₂ → ℂ) :
    G₂.ZC J h = G₁.ZC (J ∘ ψ) (h ∘ φ) := by
  unfold ZC interactionC
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr φ (Equiv.refl Bool))
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · rw [← Equiv.sum_comp ψ]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [hs, hd, Equiv.arrowCongr_apply]
  · rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Equiv.arrowCongr_apply]

/-- Complex partition function of the cover given by a wiring. -/
def coverZC {M : ℕ} (J : E → ℂ) (h : V → ℂ) (w : Wiring E M) : ℂ :=
  (G.lift w).ZC (fun a => J a.1) (fun a => h a.1)

theorem coverZC_ofReal {M : ℕ} (J : E → ℝ) (h : V → ℝ) (w : Wiring E M) :
    G.coverZC (fun e => (J e : ℂ)) (fun v => (h v : ℂ)) w = (G.coverZ J h w : ℂ) :=
  (G.lift w).ZC_ofReal _ _

end Graph

namespace DoubleCover
open Graph

variable [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E) {M : ℕ}

/-- **Antiferromagnet in a complex field on a cover of `D(G)` = ferromagnet in
the alternating complex field** (complex form of `antiferro_gauge`). -/
theorem antiferro_gaugeC (J : E × Fin 2 → ℂ) (h : V × Fin 2 → ℂ)
    (w : Wiring (E × Fin 2) M) :
    (doubleCover G).coverZC (fun e => -J e) h w =
      ((doubleCover G).lift w).ZC (fun a => J a.1)
        (fun a => (if a.1.2 = 0 then -1 else 1) * h a.1) := by
  unfold Graph.coverZC
  rw [Graph.bipartite_gaugeC _ _ _ colour (colour_proper G w)]
  congr 1
  funext a
  simp [colour]

/-- The cover of `D(G)` given by `w` and the `2M`-sheeted cover `compose w` of
`G` have the same complex `Z` (complex form of `coverZ_compose`). -/
theorem coverZC_compose (J : E → ℂ) (h : V → ℂ) (w : Wiring (E × Fin 2) M) :
    G.coverZC J h (compose w) =
      (doubleCover G).coverZC (fun a => J a.1) (fun a => h a.1) w := by
  unfold Graph.coverZC
  rw [ZC_iso ((doubleCover G).lift w) (G.lift (compose w)) (flatten V) (flatten E)]
  · rfl
  · rintro ⟨⟨e, s⟩, i⟩; rfl
  · rintro ⟨⟨e, s⟩, i⟩
    have hx := finProdFinEquiv.symm_apply_apply (s, i)
    have h1 : (finProdFinEquiv (s, i)).divNat = s := congrArg Prod.fst hx
    have h2 : (finProdFinEquiv (s, i)).modNat = i := congrArg Prod.snd hx
    simp [flatten, Graph.lift, doubleCover, compose, Equiv.permCongr_apply, pairPerm, h1, h2]

/-- Uniform complex field on a cover of `D(G)` with antiferromagnetic
couplings pulled back from `G`: the ferromagnet in the field `±h` according
to the sheet of `D(G)`. -/
theorem antiferro_uniformC (J : E → ℂ) (h : ℂ) (w : Wiring (E × Fin 2) M) :
    (doubleCover G).coverZC (fun a => -J a.1) (fun _ => h) w =
      ((doubleCover G).lift w).ZC (fun a => J a.1.1)
        (fun a => (if a.1.2 = 0 then -1 else 1) * h) :=
  antiferro_gaugeC G (fun a => J a.1) (fun _ => h) w

end DoubleCover
end IsingGraphCovers
