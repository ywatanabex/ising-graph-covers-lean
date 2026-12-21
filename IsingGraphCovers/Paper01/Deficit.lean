module

public import IsingGraphCovers.Common.Ising
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

/-! Integral representation of the pressure of a finite graph.
Part I uses this identity in the proof of Lemma 2.5, equation (2.3), and in Appendix A.

For a finite graph `X` (parallel edges kept), arbitrary real couplings `J` and a
uniform real field `h`, put
`D(h) = log Z_X(h) - Σ_e J_e - |V| h` (`deficit`) and let
`m_x(h) = ⟨σ_x⟩_{X,h}` (`mag`). Then

* `hasDerivAt_logZ`: `d/dh log Z_X(h) = Σ_x m_x(h)`;
* `deficit_eq_log`: `D(h) = log Σ_σ exp(Σ_e J_e(σ_xσ_y - 1) + h Σ_x(σ_x - 1))`;
* `tendsto_deficit`: `D(h) → 0` as `h → ∞`;
* `logZ_integral`: for every real `h`,
  `log Z_X(h) = Σ_e J_e + |V| h + ∫_h^∞ (|V| - Σ_x m_x(u)) du`,
  with the integrand nonnegative (`card_sub_sum_mag_nonneg`) and integrable
  (`integrableOn_card_sub_sum_mag`).

The integral enters with a plus sign. No sign condition on `J` and no condition `h ≥ 0` is needed for this
finite identity; the paper uses it for `h ≥ 0` and positive couplings. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Deficit
open Real Filter Topology MeasureTheory Set

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)

/-- Total spin `Σ_x σ_x`. -/
def total (s : Spin V) : ℝ := ∑ v, sign (s v)

/-- The partition function at uniform field `h`. -/
abbrev Zh (J : E → ℝ) (h : ℝ) : ℝ := G.Z J (fun _ => h)

/-- Magnetization `⟨σ_x⟩` at uniform field `h`. -/
def mag (J : E → ℝ) (h : ℝ) (x : V) : ℝ :=
  (∑ s : Spin V, sign (s x) * exp (G.interaction J s + h * total s)) / Zh G J h

/-- Log partition function minus the log weight of the all-plus configuration. -/
def deficit (J : E → ℝ) (h : ℝ) : ℝ :=
  log (Zh G J h) - ∑ e, J e - Fintype.card V * h

theorem Zh_eq (J : E → ℝ) (h : ℝ) :
    Zh G J h = ∑ s : Spin V, exp (G.interaction J s + h * total s) := by
  unfold Zh Graph.Z total
  simp_rw [Finset.mul_sum]

theorem hasDerivAt_Zh (J : E → ℝ) (h : ℝ) :
    HasDerivAt (Zh G J) (∑ s : Spin V, exp (G.interaction J s + h * total s) * total s) h := by
  have he : Zh G J = fun u => ∑ s : Spin V, exp (G.interaction J s + u * total s) :=
    funext (Zh_eq G J)
  rw [he]
  apply HasDerivAt.fun_sum
  intro s _
  have := (((hasDerivAt_id h).mul_const (total s)).const_add (G.interaction J s)).exp
  simpa using this

theorem sum_mag (J : E → ℝ) (h : ℝ) :
    ∑ x, mag G J h x =
      (∑ s : Spin V, exp (G.interaction J s + h * total s) * total s) / Zh G J h := by
  unfold mag
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm (exp _)]
  unfold total
  rw [Finset.sum_mul]

/-- **`d/dh log Z = Σ_x m_x(h)`.** -/
theorem hasDerivAt_logZ (J : E → ℝ) (h : ℝ) :
    HasDerivAt (fun u => log (Zh G J u)) (∑ x, mag G J h x) h := by
  rw [sum_mag]
  exact (hasDerivAt_Zh G J h).log (G.Z_pos J _).ne'

theorem mag_le_one (J : E → ℝ) (h : ℝ) (x : V) : mag G J h x ≤ 1 := by
  unfold mag
  rw [div_le_one (G.Z_pos J _), show G.Z J (fun _ => h) = Zh G J h from rfl, Zh_eq]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := exp_pos (G.interaction J s + h * total s)
  have : sign (s x) ≤ 1 := by cases s x <;> norm_num [sign]
  nlinarith

theorem card_sub_sum_mag_nonneg (J : E → ℝ) (h : ℝ) :
    0 ≤ (Fintype.card V : ℝ) - ∑ x, mag G J h x := by
  have : ∑ x, mag G J h x ≤ ∑ _x : V, (1 : ℝ) :=
    Finset.sum_le_sum fun x _ => mag_le_one G J h x
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  linarith

/-- The deficit has derivative `-(|V| - Σ_x m_x)`. -/
theorem hasDerivAt_deficit (J : E → ℝ) (h : ℝ) :
    HasDerivAt (deficit G J) (-((Fintype.card V : ℝ) - ∑ x, mag G J h x)) h := by
  have := ((hasDerivAt_logZ G J h).sub_const (∑ e, J e)).sub
    ((hasDerivAt_id h).const_mul (Fintype.card V : ℝ))
  convert this using 1
  · funext u; simp [deficit]
  · ring

/-- The configuration sum defining the deficit, normalized by the all-plus
ground state. -/
def ground (J : E → ℝ) (h : ℝ) : ℝ :=
  ∑ s : Spin V, exp (G.interaction J s - ∑ e, J e + h * (total s - Fintype.card V))

theorem Zh_eq_ground (J : E → ℝ) (h : ℝ) :
    Zh G J h = exp (∑ e, J e + Fintype.card V * h) * ground G J h := by
  rw [Zh_eq, ground, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← exp_add]
  congr 1
  ring

theorem ground_pos (J : E → ℝ) (h : ℝ) : 0 < ground G J h :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem deficit_eq_log (J : E → ℝ) (h : ℝ) : deficit G J h = log (ground G J h) := by
  rw [deficit, Zh_eq_ground, log_mul (exp_pos _).ne' (ground_pos G J h).ne', log_exp]
  ring

omit [DecidableEq V] in
theorem total_le (s : Spin V) : total s ≤ Fintype.card V := by
  have : total s ≤ ∑ _v : V, (1 : ℝ) :=
    Finset.sum_le_sum fun v _ => by cases s v <;> norm_num [sign]
  simpa using this

omit [DecidableEq V] in
theorem total_lt (s : Spin V) (hs : s ≠ fun _ => true) : total s < Fintype.card V := by
  obtain ⟨v, hv⟩ : ∃ v, s v ≠ true := by
    by_contra hc; push Not at hc; exact hs (funext hc)
  have : total s < ∑ _v : V, (1 : ℝ) :=
    Finset.sum_lt_sum (fun v _ => by cases s v <;> norm_num [sign])
      ⟨v, Finset.mem_univ _, by simp [Bool.eq_false_iff.mpr hv, sign]⟩
  simpa using this

theorem tendsto_ground (J : E → ℝ) : Tendsto (ground G J) atTop (𝓝 1) := by
  have hsum : (1 : ℝ) = ∑ s : Spin V, if s = (fun _ => true) then 1 else 0 := by simp
  rw [hsum]
  apply tendsto_finsetSum
  intro s _
  split_ifs with hs
  · subst hs
    have h0 : G.interaction J (fun _ => true) = ∑ e, J e := by
      simp [Graph.interaction, sign]
    have ht : total (V := V) (fun _ => true) = Fintype.card V := by simp [total, sign]
    simp only [h0, ht, sub_self, mul_zero, add_zero, exp_zero]
    exact tendsto_const_nhds
  · have hc : total s - Fintype.card V < 0 := sub_neg.mpr (total_lt s hs)
    have h1 : Tendsto (fun h : ℝ => G.interaction J s - ∑ e, J e +
        h * (total s - Fintype.card V)) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg hc)
    exact tendsto_exp_atBot.comp h1

/-- **`D(h) → 0` as `h → ∞`**, for arbitrary real couplings. -/
theorem tendsto_deficit (J : E → ℝ) : Tendsto (deficit G J) atTop (𝓝 0) := by
  have h := ((continuousAt_log one_ne_zero).tendsto).comp (tendsto_ground G J)
  rw [log_one] at h
  exact h.congr fun u => (deficit_eq_log G J u).symm

/-- **Paper I, equation (2.3) in Lemma 2.5 and Appendix A, finite form.** For
arbitrary real couplings and every real uniform field `h`,
`log Z(h) = Σ_e J_e + |V| h + ∫_h^∞ (|V| - Σ_x m_x(u)) du`. -/
theorem logZ_integral (J : E → ℝ) (h : ℝ) :
    log (Zh G J h) = ∑ e, J e + Fintype.card V * h +
      ∫ u in Ioi h, ((Fintype.card V : ℝ) - ∑ x, mag G J u x) := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun u => -deficit G J u) (a := h)
    ((hasDerivAt_deficit G J h).neg.continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_deficit G J u).neg.congr_deriv (neg_neg _))
    (fun u _ => card_sub_sum_mag_nonneg G J u)
    (by simpa using (tendsto_deficit G J).neg)
  rw [hint, deficit]
  ring

/-- The integrand is integrable on `(h, ∞)`. -/
theorem integrableOn_card_sub_sum_mag (J : E → ℝ) (h : ℝ) :
    IntegrableOn (fun u => (Fintype.card V : ℝ) - ∑ x, mag G J u x) (Ioi h) :=
  integrableOn_Ioi_deriv_of_nonneg (g := fun u => -deficit G J u)
    ((hasDerivAt_deficit G J h).neg.continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_deficit G J u).neg.congr_deriv (neg_neg _))
    (fun u _ => card_sub_sum_mag_nonneg G J u)
    (by simpa using (tendsto_deficit G J).neg)

end IsingGraphCovers.Deficit
