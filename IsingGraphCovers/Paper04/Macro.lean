module
public import IsingGraphCovers.Paper04.Ring

/-! The two macroscopic limits of Theorem A for the same base and coupling. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Circuit Orbits Hidden Filter Set Residual
open scoped Classical Topology
variable {J t : ℝ}

theorem gain_bound (h : Small E 3 J) {m : ℕ} {w : Wiring E m}
    (no : ¬ base.HasSheet w) {R : ℕ} (hr : 3 ≤ R) :
    base.gain (couplings J) 0 (P J) w ≤
      aDia (tanh J)/2 * capacity base w R + 2 * Fintype.card E * m *
        exp (-(-log (alphabet E * tanh J) / 3) * R) := by
  have hR : 1 ≤ R/3 := by omega
  have small : tanh J < 1 := by
    have := mul_le_mul_of_nonneg_right (alphabet_ge E) h.pos.le
    linarith [h.half]
  have cost : 2*(alphabet E*tanh J)^4 ≤ aDia (tanh J)/2 :=
    h.cost.trans (by change aTri (tanh J) ≤ _; linarith [aDia_gt_two_aTri h.pos small])
  have hh := bound no h.pos small h.half cost hR
  unfold couplings P
  rw [Bethe.tree_eq _ h.pos.le h.bethe,← exp_le_exp]
  rw [← factor_cover,exp_le_exp] at hh
  apply exp_le_exp.mpr
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (capacity_mono (Nat.div_mul_le_self R 3))) (half_pos (aDia_pos h.pos)).le) ?_)
  let u := alphabet E * tanh J
  have up : 0 < u := mul_pos (by linarith [alphabet_ge E]) h.pos
  have lg : log u < 0 := log_neg up (h.half.trans_lt (by norm_num))
  have h1 : (R:ℝ) / 3 ≤ (↑(R/3 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 3)]
    exact_mod_cast (Nat.lt_mul_div_succ R (by decide : 0 < 3)).le.trans_eq (Nat.mul_comm _ _)
  have hl : u^(R/3+1) ≤ exp (-(-log u / 3) * R) := by
    rw [← exp_log (pow_pos up _),log_pow,exp_le_exp,neg_div,neg_neg,div_mul_eq_mul_div]
    rw [mul_comm (log u),mul_div_right_comm]
    exact mul_le_mul_of_nonpos_right h1 lg.le
  change _ * (2 * u^(R/3+1)) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Fintype.card E:ℝ)*m by positivity)]


theorem rank_ge : 2 ≤ base.cycleRank := by rw [rank]; decide

theorem indicator (h : Small E 3 J) (ht : 0 ≤ t) :
    Tendsto (connectedRate base (couplings J) 0 (P J) t) atTop
      (𝓝 (max 0 (t*aDia (tanh J)-2))) := by
  have H := h.strict conn rank_ge
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases lt_max_iff.mp hz with hz|hz
    · filter_upwards [low_limit.eventually_const_lt hz,eventually_gt_atTop 1] with m x hm
      exact x.trans_le (range_bound conn rank_ge H ht hm).1
    have lim := tendsto_const_nhds (x := t*aDia (tanh J)-2) |>.sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at lim
    filter_upwards [lim.eventually_const_lt hz,eventually_gt_atTop 1] with m x hm
    exact x.trans_le (ring_floor h hm ht)
  let f := fun m (w : Wiring E m) =>
    if (base.lift w).support.Connected then exp (t*log m*base.gain (couplings J) 0 (P J) w) else 0
  rw [show max 0 (t*aDia (tanh J)-2) = 2*max 0 (t*(aDia (tanh J)/2)-1) by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero]; ring_nf]
  refine upper_rate (G := base) (F := f) (R₀ := 3) (C := 2*Fintype.card E)
    (hc := h.decay (by decide)) ?_ (fun _ _ => rfl) ?_
  · intro n hn
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact lt_of_lt_of_le (one_div_pos.mpr (by positivity))
      (indicator_lower conn rank_ge H hn.le (mul_nonneg ht hl.le))
  intro n hn w hp R hR
  have con : (base.lift w).support.Connected := by
    by_contra bad
    simp [f,bad] at hp
  constructor
  · have hh := connected_capacity con R
    simp only [Fintype.card_fin] at hh
    exact_mod_cast (by omega : capacity base w R ≤ 2*n+1)
  unfold f
  rw [ite_eq_left con,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (gain_bound h (connected_no_section conn rank_ge hn con) hR)
    (mul_nonneg ht (log_nonneg (by exact_mod_cast hn.le)))

theorem connected (h : Small E 3 J) (ht : 0 ≤ t) :
    Tendsto (conditionalRate base (couplings J) 0 (P J) t) atTop
      (𝓝 (max 0 (t*aDia (tanh J)-2))) := by
  apply conditional_limit conn rank_ge (indicator h ht)
  simpa using indicator h (le_refl 0)

/-- Both laws start with the true spin sum and the variational Bethe value.
The second limit uses the uniform conditional probability on connected covers. -/
theorem macroscopic : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, Law J ∧ ∀ t ≥ (0:ℝ),
    Tendsto (base.leading (couplings J) 0 (P J) t) atTop (𝓝 (max 0 (t*aK4 (tanh J)-3))) ∧
    Tendsto (conditionalRate base (couplings J) 0 (P J) t) atTop
      (𝓝 (max 0 (t*aDia (tanh J)-2))) := by
  obtain ⟨a,ha,all⟩ := all_covers
  obtain ⟨b,hb,sm⟩ := small_interval E 3
  refine ⟨min a b,lt_min ha hb,fun J hJ => ?_⟩
  have H := all J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  exact ⟨H,fun _ ht => ⟨H.leading _ ht,connected (sm J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩) ht⟩⟩

end IsingGraphCovers.Tetrahedron
