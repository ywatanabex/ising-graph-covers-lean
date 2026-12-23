module

public import IsingGraphCovers.Paper03.LeeYang

/-! Paper III, §§3.1–3.2: the real pressure as a logarithmic
potential of the field zeros.

The activity polynomial is monic of degree `|V|` (`activity_monic`), so it
factors over its multiset of roots. At a real uniform field `h`, with
`x = exp (2h)`,
`log Z(J,h) = Σ_z log ‖x - z‖ - |V| h + Σ_e J_e`
(`log_Z_zeros`), i.e. the pressure per vertex is the zero mean of
`log ‖x - ·‖` (`pressure_zeroMean`). Couplings are arbitrary real numbers;
no circle theorem is used. Under the circle hypothesis, proved for nonnegative
couplings in CircleTheorem,
the classical form
`log Z = Σ_e J_e + ½ Σ_z log (2 cosh 2h - 2 Re z)` follows (`log_Z_circle`). -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Polynomial
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)

theorem activity_monic (J : E → ℝ) : (G.activity J).Monic := by
  unfold Monic leadingCoeff
  rw [G.activity_degree J]
  simpa using G.activity_endpoint J true

/-- Factorisation over the field zeros, with multiplicity. -/
theorem activity_prod (J : E → ℝ) :
    ((G.fieldZeros J).map fun a => X - C a).prod = G.activity J :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (G.activity_monic J)
    (IsAlgClosed.card_roots_eq_natDegree)

private theorem log_norm_prod (x : ℂ) (s : Multiset ℂ)
    (hs : (s.map fun a => x - a).prod ≠ 0) :
    log ‖(s.map fun a => x - a).prod‖ = (s.map fun a => log ‖x - a‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hs ⊢
    rw [Multiset.map_cons, Multiset.sum_cons, norm_mul,
      log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hs))
        (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hs)), ih (right_ne_zero_of_mul hs)]

/-- Paper III §3.2: the logarithm of the partition function at a
real uniform field is the logarithmic potential of the field zeros. Any real
couplings. -/
theorem log_Z_zeros (J : E → ℝ) (h : ℝ) :
    log (G.Z J (fun _ => h)) =
      ((G.fieldZeros J).map fun z => log ‖(↑(exp (2*h)) : ℂ) - z‖).sum
        - Fintype.card V * h + ∑ e, J e := by
  set x : ℂ := ↑(exp (2*h))
  have hev := G.eval_activity J h
  have hprod : (G.activity J).eval x = ((G.fieldZeros J).map fun a => x - a).prod := by
    conv_lhs => rw [← G.activity_prod J]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hpos : 0 < exp ((Fintype.card V : ℝ) * h - ∑ e, J e) * G.Z J (fun _ => h) :=
    mul_pos (exp_pos _) (G.Z_pos J _)
  have hne : ((G.fieldZeros J).map fun a => x - a).prod ≠ 0 := by
    rw [← hprod, hev]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have key := log_norm_prod x _ hne
  rw [← hprod, hev, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    log_mul (exp_pos _).ne' (G.Z_pos J _).ne', log_exp] at key
  linarith

/-- Paper III §3.1: the pressure per vertex is the zero mean of
`log ‖exp (2h) - ·‖`, up to the explicit affine terms. -/
theorem pressure_zeroMean [Nonempty V] (J : E → ℝ) (h : ℝ) :
    log (G.Z J (fun _ => h)) / Fintype.card V =
      G.zeroMean J (fun z => log ‖(↑(exp (2*h)) : ℂ) - z‖) - h +
        (∑ e, J e) / Fintype.card V := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [G.log_Z_zeros J h, zeroMean]
  field_simp

private theorem log_norm_circle (h : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (hne : (↑(exp (2*h)) : ℂ) - z ≠ 0) :
    log ‖(↑(exp (2*h)) : ℂ) - z‖ = h + log (2 * cosh (2*h) - 2 * z.re) / 2 := by
  set x := exp (2*h)
  have hx : 0 < x := exp_pos _
  have hsq : ‖(↑x : ℂ) - z‖ ^ 2 = x * (2 * cosh (2*h) - 2 * z.re) := by
    have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      nlinarith
    have hc : 2 * cosh (2*h) = x + x⁻¹ := by
      rw [cosh_eq, exp_neg]; ring
    rw [Complex.sq_norm, Complex.normSq_apply, hc]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    field_simp
    nlinarith
  have hn : 0 < ‖(↑x : ℂ) - z‖ := norm_pos_iff.mpr hne
  have hf : 0 < 2 * cosh (2*h) - 2 * z.re := by
    have := pow_pos hn 2
    rw [hsq] at this
    exact pos_of_mul_pos_right this hx.le
  have := congrArg log hsq
  rw [log_pow, log_mul hx.ne' hf.ne', log_exp] at this
  push_cast at this
  linarith

/-- Paper III §3.2, under the circle theorem as a hypothesis: if every field
zero has modulus one, then at every real uniform field
`log Z = Σ_e J_e + ½ Σ_z log (2 cosh 2h - 2 Re z)`. -/
theorem log_Z_circle (J : E → ℝ) (hcirc : ∀ z ∈ G.fieldZeros J, ‖z‖ = 1) (h : ℝ) :
    log (G.Z J (fun _ => h)) =
      ∑ e, J e + ((G.fieldZeros J).map fun z => log (2 * cosh (2*h) - 2 * z.re)).sum / 2 := by
  have hroot : ∀ z ∈ G.fieldZeros J, (↑(exp (2*h)) : ℂ) - z ≠ 0 := by
    intro z hz e
    have hx : (↑(exp (2*h)) : ℂ) = z := sub_eq_zero.mp e
    have hr := (Polynomial.mem_roots (G.activity_ne_zero J)).mp hz
    rw [IsRoot, ← hx, G.eval_activity J h] at hr
    exact (Complex.ofReal_ne_zero.mpr (mul_pos (exp_pos _) (G.Z_pos J _)).ne') hr
  rw [G.log_Z_zeros J h, Multiset.map_congr rfl fun z hz => log_norm_circle h (hcirc z hz)
    (hroot z hz), Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
    fieldZeros_card, Multiset.sum_map_div]
  simp only [nsmul_eq_mul]
  ring

end IsingGraphCovers.Graph
