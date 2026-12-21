module
public import IsingGraphCovers.Paper01.UniformMoment
public import IsingGraphCovers.Paper01.LogWeight

/-! The small-window probabilities on the residual tuples. All inequalities are finite. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

variable {D : Type} [Fintype D] [DecidableEq D] {θ x : ℝ} {n m : ℕ}
    (v : ∀ m, Wiring D m → ℝ)

def band (m n : ℕ) (d x : ℝ) :=
  mean (free D m) fun w => if |d + v m w / size n - x| ≤ width n then 1 else 0

def total (n : ℕ) (x : ℝ) :=
  ∑ l ∈ Finset.range (n+2), weight (Fintype.card D) (n+1) l *
    band v (n+1-l) n (l / size n) x

theorem band_nonneg (m n : ℕ) (d x : ℝ) : 0 ≤ band v m n d x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (denom_pos ..).le

variable {v}

theorem band_zero (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ))
    {d : ℝ} (hd : x + width n < d) : band v m n d x = 0 := by
  unfold band mean
  rw [Finset.sum_eq_zero,zero_div]
  intro w _
  refine ite_eq_right (not_le.mpr ?_)
  exact lt_of_lt_of_le (by linarith [div_nonneg (hs m w).1 (size_pos n).le]) (le_abs_self _)

omit [DecidableEq D] in
private theorem scale (A : Finset (Wiring D m)) (f : Wiring D m → ℝ) (c : ℝ) :
    mean A (fun w => c * f w) = c * mean A f := by
  rw [mean, mean, ← Finset.mul_sum, mul_div_assoc]

/-- Markov bound. Keeping the signed threshold also covers windows straddling d. -/
theorem band_upper (hu : Uniform v θ) (hp : 0 < θ) :
    ∀ᶠ n in atTop, ∀ m ≤ n+1, ∀ d x : ℝ,
      band v m n d x ≤ exp (size n *
        (θ/2 / log (size n) - θ * log (size n) * (x - width n - d))) := by
  filter_upwards [hu (θ/2) (by positivity), size_atTop.eventually (eventually_gt_atTop 1)]
    with n hn hN m hm d x
  let q := θ * log (size n)
  let b := size n * (x - width n - d)
  have hq := mul_pos hp (log_pos hN)
  have h : exp (q*b) * band v m n d x ≤ moment v m q := by
    rw [band, ← scale]
    apply mean_mono
    intro w _
    split
    next he =>
      rw [mul_one,exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ hq.le
      unfold b
      rw [mul_comm]
      exact (le_div_iff₀ (size_pos n)).mp (show x - width n - d ≤ v m w / size n by
        linarith [(abs_le.mp he).1])
    next => rw [mul_zero]; exact (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (q*b))
  rw [← exp_add]
  apply (h.trans (hn m hm)).trans
  exact le_of_eq (congrArg exp (by unfold q b; ring))

theorem log_scale : Tendsto (fun n => size n / log (size n)) atTop atTop := by
  have hs : Tendsto (fun n => log (size n) / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp size_atTop
  have ht : Tendsto (fun n => log (size n) / size n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, by
      filter_upwards [size_atTop.eventually (eventually_gt_atTop 1)] with n h
      exact div_pos (log_pos h) (size_pos n)⟩
  simpa [Pi.inv_def] using ht.inv_tendsto_nhdsGT_zero

theorem band_lower (hr : 2 ≤ Fintype.card D) (hu : Uniform v θ) (hp : 0 < θ)
    (hs : ∀ (m : ℕ) w, v m w ∈ Icc 0 (m:ℝ)) :
    ∀ᶠ n in atTop, ∀ m ≤ n+1, 2 ≤ m → ∀ d x : ℝ, d ≤ x → x-d ≤ width n →
      1/4 ≤ band v m n d x := by
  filter_upwards [hu (θ/2) (by positivity),size_atTop.eventually (eventually_gt_atTop 1),
    log_scale.eventually (eventually_ge_atTop (log 4 / (θ/2)))] with n hn hN hL m hm h2 d x hd hx
  let q := θ * log (size n)
  let b := size n * width n
  have hq := mul_pos hp (log_pos hN)
  have h : mean (free D m) (fun _ => 1) ≤
      band v m n d x + exp (-(q*b)) * moment v m q := by
    rw [band,moment,← scale,mean,mean,mean,← add_div,← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (denom_pos ..).le
    split
    · exact le_add_of_nonneg_right (by positivity)
    next he =>
      rw [zero_add,← exp_add,one_le_exp_iff]
      have hb : b ≤ v m w := by
        by_contra! h
        have t := (div_lt_iff₀ (size_pos n)).mpr (h.trans_eq (mul_comm ..))
        exact he (abs_le.mpr ⟨by linarith [div_nonneg (hs m w).1 (size_pos n).le],
          by linarith⟩)
      linarith [mul_le_mul_of_nonneg_left hb hq.le]
  have tail : exp (-(q*b)) * moment v m q ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_left (hn m hm) (exp_pos (-(q*b))).le).trans
    rw [← exp_add,one_div, ← exp_log (show (0:ℝ) < 4 by norm_num),← exp_neg, exp_le_exp]
    change log 4 / (θ/2) ≤ size n / log (size n) at hL
    rw [div_le_iff₀ (by positivity)] at hL
    have eq : q*b = θ * size n / log (size n) := by
      have hnz := (log_pos hN).ne'
      unfold q b width
      field_simp
    rw [eq]
    simp only [div_eq_mul_inv] at hL ⊢
    linarith
  linarith [free_half hr h2]

end IsingGraphCovers.Residual
