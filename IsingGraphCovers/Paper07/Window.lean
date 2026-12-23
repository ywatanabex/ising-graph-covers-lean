module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-! Fixed-point window for a tilted permutation. The parameter `a` is log(b₁/M).
CycleBounds and CycleLaw use the gap and rounding estimate to bound both tails. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open Real Filter Topology Finset

def profile (a x : ℝ) := x * (1 + a) - x * log x
def center (a : ℝ) := min 1 (exp a)

private lemma log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith [(le_div_iff₀ hy).mp (show log x - log y + 1 ≤ x / y by linarith)]

private lemma log_slope {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) :
    y - x ≤ log y - log x := by
  have p := log_le_log hx h
  nlinarith [log_step hx (hx.trans_le h)]

theorem profile_gap (a x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (x - center a)^2 / 2 ≤ profile a (center a) - profile a x := by
  let t := center a
  have ht : 0 < t := lt_min one_pos (exp_pos a)
  have ht' : t ≤ 1 := min_le_left _ _
  let f := fun z : ℝ => profile a z + (z - t)^2 / 2
  have hc : Continuous f :=
    ((continuous_id.mul continuous_const).sub continuous_mul_log).add
      (((continuous_id.sub continuous_const).pow 2).div_const 2)
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt f (a - log z + (z - t)) z := by
    convert (((hasDerivAt_id' z).mul_const (1+a)).sub (hasDerivAt_mul_log hz.ne')).add
      ((((hasDerivAt_id' z).sub_const t).pow 2).div_const 2) using 1
    · funext y; simp [f, profile]
    · norm_num; ring
  have hf : f x ≤ f t := by
    rcases le_or_gt x t with h|h
    · have hm : MonotoneOn f (Set.Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn
        · rw [interior_Icc]
          exact fun z hz => (hd z hz.1).differentiableAt.differentiableWithinAt
        rw [interior_Icc]
        intro z hz
        rw [(hd z hz.1).deriv]
        have ha : log t ≤ a := (log_le_log ht (min_le_right _ _)).trans_eq (log_exp a)
        linarith [log_slope hz.1 hz.2.le ht']
      exact hm ⟨hx,h⟩ ⟨ht.le,le_rfl⟩ h
    · have ha : log t = a := by
        unfold t center at *
        rw [min_eq_right (by grind : exp a ≤ 1), log_exp]
      have hm : AntitoneOn f (Set.Icc t 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn
        · rw [interior_Icc]
          exact fun z hz => (hd z (ht.trans hz.1)).differentiableAt.differentiableWithinAt
        rw [interior_Icc]
        intro z hz
        rw [(hd z (ht.trans hz.1)).deriv]
        linarith [log_slope ht hz.1.le hz.2.le]
      exact hm ⟨le_rfl,ht'⟩ ⟨h.le,hx'⟩ h.le
  unfold f t at hf
  linarith

def factError (n : ℕ) := log n.factorial - (n : ℝ) * log n + n

theorem factError_bounds (n : ℕ) : 0 ≤ factError n ∧ factError n ≤ 1 + log n := by
  induction n with
  | zero => norm_num [factError]
  | succ n ih =>
    by_cases hn : n = 0
    · norm_num [hn, factError]
    have h : 0 < (n : ℝ) := by positivity
    have h' : 0 < (n : ℝ) + 1 := by positivity
    unfold factError at *
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul h'.ne' (by positivity)]
    constructor
    · linarith [log_step h' h]
    · linarith [log_step h h']

private lemma log_over_nat :
    Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem factorial_shift :
    Tendsto (fun n : ℕ => log n.factorial / (n : ℝ) - log n) atTop (𝓝 (-1)) := by
  have hu := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun n : ℕ => factError n / n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => (1 + log n) / (n : ℝ)) atTop (𝓝 0) by
        simpa [add_div] using hu.add log_over_nat)
    · exact fun n => div_nonneg (factError_bounds n).1 (by positivity)
    · exact fun n => div_le_div_of_nonneg_right (factError_bounds n).2 (by positivity)
  apply (show Tendsto (fun n : ℕ => factError n / n - 1) atTop (𝓝 (-1)) by
    simpa using he.sub_const 1).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold factError
  field_simp
  ring

/-- The missing count `n-1` would require a permutation moving just one point. -/
def counts (n : ℕ) := (range (n+1)).filter fun k => k+1 ≠ n

lemma mem_counts {k n : ℕ} : k ∈ counts n ↔ k ≤ n ∧ k+1 ≠ n := by
  simp [counts]

private lemma fraction_le {n k : ℕ} (hk : k ∈ counts n) : (k : ℝ) / n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  apply (div_le_one (by positivity : (0 : ℝ) < n)).2
  exact_mod_cast (mem_counts.mp hk).1

theorem round_profile {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    ∃ k ∈ counts n, (n : ℝ) * (profile a (center a) - profile a (k / (n : ℝ))) ≤
      2 * (1 + |a|) := by
  let t := center a
  have ht : 0 < t := lt_min one_pos (exp_pos a)
  have ht' : t ≤ 1 := min_le_left _ _
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let m := ⌊(n : ℝ) * t⌋₊
  have hm : (m : ℝ) ≤ n * t := Nat.floor_le (by positivity)
  have hm' : (n : ℝ) * t < m + 1 := Nat.lt_floor_add_one _
  have hmn : m ≤ n := by exact_mod_cast (show (m : ℝ) ≤ n by nlinarith)
  let k := if m + 1 = n then m - 1 else m
  have hk : k ∈ counts n := by rw [mem_counts]; unfold k; split <;> omega
  have hl : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by unfold k; split <;> omega)
  have hu : (m : ℝ) ≤ k + 1 := by exact_mod_cast (show m ≤ k + 1 by unfold k; split <;> omega)
  let x := (k : ℝ) / n
  have hx : x ≤ t := (div_le_iff₀ hp).2 (by linarith)
  have hxt : (n : ℝ) * x = k := mul_div_cancel₀ _ hp.ne'
  have hlog : x * log x ≤ x * log t := by
    rcases (show 0 ≤ x by unfold x; positivity).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (log_le_log h hx) h.le
  have ha : 1 + a - log t ≤ 1 + |a| := by
    unfold t center
    rcases le_total 1 (exp a) with h|h
    · rw [min_eq_left h, log_one]; linarith [le_abs_self a]
    rw [min_eq_right h, log_exp]; linarith [abs_nonneg a]
  refine ⟨k,hk,?_⟩
  calc
    _ ≤ (n : ℝ) * ((t-x) * (1+|a|)) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      change profile a t - profile a x ≤ _
      unfold profile
      linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hx)]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsingGraphCovers.PaperVII
