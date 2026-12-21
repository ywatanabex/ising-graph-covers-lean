module
public import IsingGraphCovers.Paper01.FixedSheets

/-! Transfer (R) from log m to log M. The tilt is in units of the one-sheet excess. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

variable {D : Type} [Fintype D] [DecidableEq D]
    (v : ∀ m, Wiring D m → ℝ)

/-- Restricted expectation, divided by the number of *all* tuples. -/
def moment (m : ℕ) (q : ℝ) :=
  mean (free D m) fun w => exp (q * v m w)

/-- In units v = U/a the slope b equals r + aε. -/
def Estimate : Prop :=
  ∃ b δ C : ℝ, Fintype.card D < b ∧ 0 < δ ∧ 0 < C ∧
    ∀ᶠ m : ℕ in atTop, log (moment v m (b * log m)) ≤ C * (m:ℝ)^(1-δ)

/-- This is the scale needed to discard the residual tail at width (log M)⁻². -/
def Uniform (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ m ≤ n+1,
    moment v m (θ * log (size n)) ≤ exp (η * size n / log (size n))

omit [DecidableEq D] in
theorem mean_mono {M : ℕ} (A : Finset (Wiring D M)) {f g : Wiring D M → ℝ}
    (h : ∀ w ∈ A, f w ≤ g w) : mean A f ≤ mean A g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (denom_pos ..).le

theorem mean_bound {M : ℕ} (A : Finset (Wiring D M)) {f : Wiring D M → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ w ∈ A, f w ≤ c) : mean A f ≤ c := by
  rw [mean,div_le_iff₀ (denom_pos ..),mul_comm]
  have bd : (A.card:ℝ) ≤ denom (Fintype.card D) M := by
    unfold denom
    exact_mod_cast (A.card_le_univ.trans_eq (Wiring.count ..))
  exact (A.sum_le_card_nsmul f c h).trans (by rw [nsmul_eq_mul]; gcongr)

private theorem small {α η : ℝ} (hα : α < 1) (K : ℝ) (he : 0 < η) :
    ∀ᶠ n in atTop,
      K * log (size n) * size n ^ α ≤ η * size n / log (size n) := by
  have h := (((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hα)).tendsto_div_nhds_zero).comp
    size_atTop).const_mul K
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const he, size_atTop.eventually (eventually_gt_atTop 1)]
    with n hb hn
  change K * (log (size n) ^ (2:ℝ) / size n ^ ((1:ℝ)-α)) < η at hb
  have hp := size_pos n
  rw [rpow_two, rpow_sub hp, rpow_one,div_div_eq_mul_div,← mul_div_assoc,
    div_lt_iff₀ hp] at hb
  rw [le_div_iff₀ (log_pos hn)]
  linarith

variable {v}

theorem uniform (H : Estimate v) (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ)) :
    ∃ θ : ℝ, Fintype.card D < θ ∧ Uniform v θ := by
  obtain ⟨b,δ,C,hb,hδ,hC,h⟩ := H
  obtain ⟨θ,hθ,ht⟩ := exists_between hb
  have hp : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg _) hθ
  have bp := hp.trans ht
  let α := max (θ/b) (1-δ)
  have ap : 0 < α := lt_of_lt_of_le (div_pos hp bp) (le_max_left ..)
  have al : α < 1 := max_lt ((div_lt_one bp).mpr ht) (by linarith)
  have ab : θ ≤ α * b := (div_le_iff₀ bp).mp (le_max_left ..)
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨θ,hθ,fun η he => ?_⟩
  filter_upwards [((tendsto_rpow_atTop ap).comp size_atTop).eventually
    (eventually_ge_atTop ((N:ℝ)+1)), (tendsto_log_atTop.comp size_atTop).eventually
    (eventually_ge_atTop 1), small al (C+θ) he] with n hn hL hsmall m hm
  change (N:ℝ)+1 ≤ size n ^ α at hn
  change 1 ≤ log (size n) at hL
  have hL0 : 0 ≤ log (size n) := by linarith
  have hm' : (m:ℝ) ≤ size n := by unfold size; exact_mod_cast hm
  refine le_trans ?_ (exp_le_exp.mpr hsmall)
  rcases le_total (m:ℝ) (size n ^ α) with hlow|hhigh
  · apply mean_bound _ (exp_pos _).le
    intro w _
    rw [exp_le_exp]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : θ ≤ C+θ) hL0)
      ((hs m w).2.trans hlow) (hs m w).1 (by positivity)
  have hm1 : (1:ℝ) ≤ m := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have hmN : N ≤ m := by exact_mod_cast (show (N:ℝ) ≤ m by linarith)
  have ht' : θ * log (size n) ≤ b * log m := by
    have ha := log_le_log (rpow_pos_of_pos (size_pos n) α) hhigh
    rw [log_rpow (size_pos n)] at ha
    linarith [mul_le_mul_of_nonneg_left ha bp.le, mul_le_mul_of_nonneg_right ab hL0]
  calc
    _ ≤ moment v m (b * log m) := by
      exact mean_mono _ fun w _ => exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right ht' (hs m w).1)
    _ ≤ exp (C * (m:ℝ)^(1-δ)) := le_exp_of_log_le (hN m hmN)
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have c : C ≤ (C+θ) * log (size n) := by
        linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ C+θ by positivity)]
      exact mul_le_mul c ((rpow_le_rpow_of_exponent_le hm1 (le_max_right _ _)).trans
        (rpow_le_rpow (by positivity) hm' ap.le)) (by positivity) (by positivity)

end IsingGraphCovers.Residual
