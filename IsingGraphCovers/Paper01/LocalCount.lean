module
public import IsingGraphCovers.Paper01.ResidualBand

/-! Paper I, Theorem A(a). Optimize the window bounds uniformly over the closed unit interval. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

private theorem modulus (r : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ d ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
      |d-x| < δ → |Rate.rate r 0 d - Rate.rate r 0 x| < ε := by
  simpa only [Real.dist_eq] using Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 1) (Count.continuous_rate r 0).continuousOn) ε he

/-- Away from the window the strict slope gap absorbs the bounded score.
Near it one uses uniform continuity (even at the two endpoints). -/
private theorem compare_score {r θ ε : ℝ} (hr : 0 ≤ r) (ht : r < θ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ d ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, d ≤ x + width n →
      baseScore r n d + (θ/2 / log (size n) - θ * log (size n) * (x - width n - d))
      ≤ baseScore r n x + ε := by
  have hp : 0 < θ := hr.trans_lt ht
  obtain ⟨δ,hd,hδ⟩ := modulus r (show 0 < ε/2 by positivity)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Count.continuous_rate r 0).continuousOn
  have htend := tendsto_log_atTop.comp size_atTop
  have hsmall := htend.inv_tendsto_atTop.const_mul (3*θ)
  rw [mul_zero] at hsmall
  filter_upwards [width_vanish.eventually_lt_const hd,
    htend.eventually (eventually_ge_atTop (2*C / ((θ-r)*δ))),
    size_atTop.eventually (eventually_gt_atTop 1),hsmall.eventually_lt_const
      (show 0 < ε/2 by positivity)] with n hw hb hn hs d hdu x hx hdx
  have hL := log_pos hn
  have hw0 : 0 ≤ width n := sq_nonneg _
  have hw1 : log (size n) * width n = (log (size n))⁻¹ := by
    unfold width
    field_simp
  change 3*θ * (log (size n))⁻¹ < ε/2 at hs
  have cost : Rate.rate r 0 d - Rate.rate r 0 x ≤
      ε/2 + (θ-r) * log (size n) * (x + width n - d) := by
    by_cases h : x-d < δ
    · have a := (abs_lt.mp (hδ d hdu x hx (abs_lt.mpr ⟨by linarith,by linarith⟩))).2
      exact a.le.trans (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.le) hL.le) (sub_nonneg.mpr hdx)))
    have hx' := hC x hx
    have hd' := hC d hdu
    rw [Real.norm_eq_abs, abs_le] at hx' hd'
    change 2*C / ((θ-r)*δ) ≤ log (size n) at hb
    rw [div_le_iff₀ (mul_pos (sub_pos.mpr ht) hd)] at hb
    have a := mul_le_mul_of_nonneg_left
      (show δ ≤ x + width n - d by linarith) (mul_nonneg (sub_nonneg.mpr ht.le) hL.le)
    linarith
  unfold baseScore
  rw [div_eq_mul_inv (θ / 2)]
  have e := mul_nonneg hr (inv_nonneg.mpr hL.le)
  have e' := mul_nonneg hp.le (inv_nonneg.mpr hL.le)
  linarith [congrArg (fun y => θ*y) hw1,congrArg (fun y => r*y) hw1]

private theorem sheet_mem {n l : ℕ} (hl : l ≤ n+1) :
    (l:ℝ) / size n ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (size_pos n).le, (div_le_one (size_pos n)).mpr
    (by unfold size; exact_mod_cast hl)⟩

variable {D : Type} [Fintype D] [DecidableEq D] {θ ε : ℝ} {v : ∀ m, Wiring D m → ℝ}

theorem total_upper (ht : Fintype.card D < θ) (hu : Uniform v θ)
    (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      total v n x ≤ exp (size n * (baseScore (Fintype.card D) n x + ε)) := by
  let r := Fintype.card D
  have hp : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  have hd : 0 < ε/3 := by positivity
  filter_upwards [compare_score (Nat.cast_nonneg _) ht hd, weight_uniform r hd,
    band_upper hu hp,grid_cost hd] with n cmp hw hb hg x hx
  let A := exp (size n * (baseScore r n x + 2 * (ε/3)))
  have hM := size_pos n
  calc
    total v n x ≤ ∑ _ ∈ Finset.range (n+2), A := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [Finset.mem_range] at hl
      have hl' : l ≤ n+1 := by omega
      by_cases hd' : (l:ℝ) / size n ≤ x + width n
      · have hw' := (abs_le.mp (hw l hl')).2
        have hu' : weight r (n+1) l ≤ exp (size n *
            (baseScore r n (l / size n) + ε/3)) := le_exp_of_log_le (by linarith)
        refine (mul_le_mul hu' (hb (n+1-l) (Nat.sub_le ..) _ x)
          (band_nonneg ..) (exp_pos _).le).trans ?_
        rw [← exp_add]
        apply exp_le_exp.mpr
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ hM.le
        linarith [cmp _ (sheet_mem hl') x hx hd']
      · rw [band_zero hs (lt_of_not_ge hd'),mul_zero]
        exact (exp_pos _).le
    _ = (size n+1) * A := by
      simp only [Finset.sum_const, Finset.card_range,nsmul_eq_mul,size]
      push_cast
      ring
    _ ≤ exp (size n * (ε/3)) * A := mul_le_mul_of_nonneg_right hg (exp_pos _).le
    _ = _ := by unfold A r; rw [← exp_add]; congr 1; ring

/-- Leave at least two sheets, even at x = 1. A residual of size one
would have zero free mass. The maximal rounding error is 2/M. -/
private theorem rounding :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∃ l : ℕ, l ≤ n+1 ∧ 2 ≤ n+1-l ∧
      (l:ℝ) / size n ≤ x ∧ x - l / size n ≤ width n := by
  have small : Tendsto (fun n => log (size n)^2 / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp size_atTop
  filter_upwards [eventually_ge_atTop 1, size_atTop.eventually (eventually_gt_atTop 1),
    small.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn hM hsmall x hx
  let l := min ⌊size n * x⌋₊ (n+1-2)
  have hp := size_pos n
  have mesh : 2 ≤ size n * width n := by
    rw [width, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (log_pos hM) 2)]
    rw [div_lt_div_iff₀ hp (by norm_num)] at hsmall
    linarith
  have down : (l:ℝ) ≤ size n * x :=
    le_trans (Nat.cast_le.mpr (min_le_left ..)) (Nat.floor_le (mul_nonneg hp.le hx.1))
  have up : size n * x ≤ l + (2:ℝ) := by
    unfold l
    rw [Nat.cast_min, ← min_add_add_right, le_min_iff]
    refine ⟨by linarith [Nat.lt_floor_add_one (size n * x)], ?_⟩
    rw [Nat.cast_sub (show 2 ≤ n+1 by omega),Nat.cast_ofNat,sub_add_cancel]
    exact mul_le_of_le_one_right hp.le hx.2
  refine ⟨l,by unfold l; omega,by unfold l; omega,(div_le_iff₀ hp).mpr
    (down.trans_eq (mul_comm ..)),?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne']
  linarith

theorem total_lower (hr : 2 ≤ Fintype.card D) (ht : Fintype.card D < θ) (hu : Uniform v θ)
    (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      exp (size n * (baseScore (Fintype.card D) n x - ε)) ≤ total v n x := by
  let r := Fintype.card D
  have hp : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  have hd : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,mc⟩ := modulus r hd
  filter_upwards [rounding,band_lower hr hu hp hs, weight_uniform r hd,
    width_vanish.eventually_lt_const hδ, size_atTop.eventually (eventually_ge_atTop 1),
    size_atTop.eventually (eventually_ge_atTop (log 4 / (ε/3)))] with n rnd hb hw hδ' hn hc x hx
  obtain ⟨l,hl,h2,hx',hw'⟩ := rnd x hx
  have bd := hb (n+1-l) (Nat.sub_le ..) h2 _ x hx' hw'
  have hm := size_pos n
  have wp := weight_pos r hl
  have lower : exp (size n * (baseScore r n x - ε)) ≤ weight r (n+1) l * (1/4) := by
    rw [← le_log_iff_exp_le (by positivity),log_mul wp.ne' (by norm_num),
      one_div,log_inv]
    have cmp := (abs_lt.mp (mc _ (sheet_mem hl) x hx
      (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx')];exact hw'.trans_lt hδ'))).1
    have grow := mul_le_mul_of_nonneg_left hx'
      (mul_nonneg (Nat.cast_nonneg r) (log_nonneg hn))
    have sc : baseScore r n x - ε/3 ≤ baseScore r n (l / size n) := by
      unfold baseScore; linarith
    rw [div_le_iff₀ hd] at hc
    linarith [(abs_le.mp (hw l hl)).1,mul_le_mul_of_nonneg_left sc hm.le]
  apply (lower.trans (mul_le_mul_of_nonneg_left bd wp.le)).trans
  apply Finset.single_le_sum _ (show l ∈ Finset.range (n+2) by rw [Finset.mem_range]; omega)
  intro k hk
  rw [Finset.mem_range] at hk
  exact mul_nonneg (weight_pos _ (by omega)).le (band_nonneg ..)

/-- Uniform two-term logarithmic count for the exact decomposition. -/
theorem local_count (hr : 2 ≤ Fintype.card D) (H : Estimate v)
    (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, 0 < total v n x ∧
      |log (total v n x) - size n * baseScore (Fintype.card D) n x| ≤ size n * ε := by
  obtain ⟨θ,ht,hu⟩ := uniform H hs
  filter_upwards [total_lower hr ht hu hs he,total_upper ht hu hs he] with n lo hi x hx
  have hp := (exp_pos _).trans_le (lo x hx)
  refine ⟨hp,abs_le.mpr ?_⟩
  constructor <;> linarith [(le_log_iff_exp_le hp).mpr (lo x hx),
    (log_le_iff_le_exp hp).mpr (hi x hx)]

end IsingGraphCovers.Residual
