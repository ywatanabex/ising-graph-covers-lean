module

public import IsingGraphCovers.Paper07.Spectral
public import IsingGraphCovers.Paper07.Scalar
public import IsingGraphCovers.Paper07.Jacobian

/-! Paper VII, Proposition 3.2 under (W). The comparison matrix is tested
on the base. The external fields on a lift are arbitrary. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Real

variable {V E : Type} (G : Graph V E) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The conclusions on one graph, before normalizing by the sheet number. -/
structure RootCounts (a : E → ℝ) (b : V → ℝ) : Prop where
  sectors : OnePerSector G a b
  nonsingular : ∀ y : RealRoot G a b, Function.Bijective (fderiv ℝ (residual G a b) y.val)
  ratio_nonsingular : ∀ y : RealRoot G a b,
    Function.Bijective (fderiv ℝ (ratioResidual G a b) y.val)
  positive : Nat.card (PositiveRoot G a b) = 1
  real : Nat.card (RealRoot G a b) = 2 ^ G.cycleRank

/-- Shared counting step for the weak-coupling and strong-field tests. -/
theorem counts_of_steps {a : E → ℝ} {b : V → ℝ}
    (ha : ∀ e, 0 < a e) (ha1 : ∀ e, a e ≠ 1) (hb : ∀ v, 0 < b v)
    (hu : ∀ S, Eulerian G S → ∃! x, step G a b S x = x)
    (hj : ∀ y : RealRoot G a b, Function.Bijective (fderiv ℝ (residual G a b) y.val)) :
    RootCounts G a b := by
  have hs := signedRoots G ha hb
  have hc := one_per_sector G ha ha1 hb hu
  exact ⟨hc, hj, fun y => ratio_jacobian_bijective G y (hj y),
    card_positiveRoot_eq G a b hs hc, Eulerian.card_realRoot_eq_pow G a b hb hs hc⟩

theorem counts_of_weak {J : E → ℝ} (hJ : ∀ e, J e ≠ 0)
    (hw : Weak G (fun e => |tanh (J e)|)) (h : V → ℝ) :
    RootCounts G (fun e => exp (2 * J e)) (fun v => exp (2 * h v)) := by
  let a := fun e => exp (2 * J e)
  let b := fun v => exp (2 * h v)
  have ha (e) : 0 < a e := exp_pos _
  have hb (v) : 0 < b v := exp_pos _
  have ha1 (e) : a e ≠ 1 :=
    mt (exp_eq_one_iff _).mp (mul_ne_zero two_ne_zero (hJ e))
  have ht (e) : 0 < gain (a e) :=
    div_pos (abs_pos.mpr (sub_ne_zero.mpr (ha1 e))) (by have := ha e; positivity)
  have hlt (e) : gain (a e) < 1 := by
    simpa only [a, gain_exp] using abs_tanh_lt_one (J e)
  have hweak : Weak G (fun e => gain (a e)) := by simpa only [a, gain_exp] using hw
  exact counts_of_steps G ha ha1 hb
    (fun _ hs => unique_step G b hs ht hlt hweak (fun e => update_lipschitz (ha e)))
    (jacobian_bijective G ha hb ht hlt hweak)

variable {M : ℕ}

/-- No lower bound on the cycle rank. Cast before subtracting, using the
incidence rank inequality on the lift, to include trees. -/
theorem log_rate [NeZero M] (w : Wiring E M) {a : E × Fin M → ℝ} {b : V × Fin M → ℝ}
    (hr : Nat.card (RealRoot (G.lift w) a b) = 2 ^ (G.lift w).cycleRank) :
    log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
      (Fintype.card E : ℝ) - Fintype.card V + ((G.lift w).components : ℝ) / M := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hlog : log 2 ≠ 0 := ne_of_gt (log_pos (by norm_num))
  rw [hr, Nat.cast_pow, Nat.cast_ofNat, log_pow, Graph.cycleRank,
    Nat.cast_sub (Eulerian.card_vertex_le (G.lift w)), Nat.cast_add, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  field_simp
  ring

/-- Connected-base form of the per-sheet count for either measurement test. -/
theorem log_rate_connected [NeZero M] (hG : G.support.Connected) (w : Wiring E M)
    {a : E × Fin M → ℝ} {b : V × Fin M → ℝ} (hc : RootCounts (G.lift w) a b) :
    log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
      (G.cycleRank : ℝ) - 1 + ((G.lift w).components : ℝ) / M := by
  refine (log_rate G w hc.real).trans ?_
  have hcG : G.components = 1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hG
  rw [Graph.cycleRank, Nat.cast_sub (Eulerian.card_vertex_le G), Nat.cast_add, hcG, Nat.cast_one]
  ring

/-- Weak-coupling counts with no connectivity hypothesis on the base or the lift. -/
theorem weak_on_lift [NeZero M] (w : Wiring E M) {J : E → ℝ}
    (hJ : ∀ e, J e ≠ 0)
    (hr : radius (comparison G (fun e => |tanh (J e)|)) < 1)
    (h : V × Fin M → ℝ) :
    let a := fun e : E × Fin M => exp (2 * J e.1)
    let b := fun v => exp (2 * h v)
    RootCounts (G.lift w) a b ∧
      log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
        (Fintype.card E : ℝ) - Fintype.card V + ((G.lift w).components : ℝ) / M := by
  have hp := weak_of_spectral_radius G (fun e => abs_nonneg _) (fun e => abs_tanh_lt_one (J e)) hr
  have hc := counts_of_weak (G.lift w) (J := fun e => J e.1)
    (fun e => hJ e.1) (weak_lift G hp w) h
  exact ⟨hc, log_rate G w hc.real⟩

/-- Proposition 3.2, weak coupling. The only smallness test is on the base.
The cycle rank is cast to ℝ before subtracting one, including for trees. -/
theorem proposition32_weak [NeZero M] (hG : G.support.Connected) (w : Wiring E M)
    {J : E → ℝ} (hJ : ∀ e, J e ≠ 0)
    (hr : radius (comparison G (fun e => |tanh (J e)|)) < 1)
    (h : V × Fin M → ℝ) :
    let a := fun e : E × Fin M => exp (2 * J e.1)
    let b := fun v => exp (2 * h v)
    RootCounts (G.lift w) a b ∧
      log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
        (G.cycleRank : ℝ) - 1 + ((G.lift w).components : ℝ) / M := by
  have hc := (weak_on_lift G w hJ hr h).1
  exact ⟨hc, log_rate_connected G hG w hc⟩

/-- The elementary degree test gives the same counts and nonsingularity. -/
theorem counts_of_degree_bound {D : ℕ} (w : Wiring E M) {J : E → ℝ}
    (hJ : ∀ e, J e ≠ 0) (hD : ∀ v, (incoming G v).card ≤ D)
    (hbound : ∀ e, (D + 1 : ℝ) * |tanh (J e)| < 1) (h : V × Fin M → ℝ) :
    RootCounts (G.lift w) (fun e => exp (2 * J e.1)) (fun v => exp (2 * h v)) :=
  counts_of_weak (G.lift w) (J := fun e => J e.1) (fun e => hJ e.1)
    (weak_lift G (weak_of_degree_le G hD (fun _ => abs_nonneg _) hbound) w) h

end IsingGraphCovers.PaperVII
