module
public import IsingGraphCovers.Paper01.FixedSheets

/-! Uniform error in the logarithmic weight, with no endpoint singularity. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

private def main (x : ℝ) := x * log x - x

private theorem step {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 ∧ 1 ≤ (x+1) * (log (x+1) - log x) := by
  have hp : 0 < x+1 := by positivity
  have a := log_le_sub_one_of_pos (div_pos hp hx)
  have b := log_le_sub_one_of_pos (div_pos hx hp)
  rw [log_div hp.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at a
  rw [log_div hx.ne' hp.ne', le_sub_iff_add_le, le_div_iff₀ hp] at b
  constructor <;> linarith

private theorem fac (k : ℕ) :
    0 ≤ log (k.factorial:ℝ) - main k ∧
    log (k.factorial:ℝ) - main k ≤ 1 + log k := by
  induction k with
  | zero => simp [main]
  | succ k ih =>
    rcases eq_or_ne k 0 with h|h
    · subst k; norm_num [main]
    have hp : 0 < (k:ℝ) := by positivity
    have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    obtain ⟨a,b⟩ := step hp
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) hf.ne']
    unfold main at *
    constructor <;> linarith [ih.1,ih.2]

private theorem fac_bd (k M : ℕ) (hk : k ≤ M) (hm : 1 ≤ (M:ℝ)) :
    |log (k.factorial:ℝ) - main k| ≤ 1 + log M := by
  rw [abs_of_nonneg (fac k).1]
  refine (fac k).2.trans (add_le_add le_rfl ?_)
  by_cases h : k = 0
  · simpa [h] using log_nonneg hm
  exact log_le_log (by positivity) (by exact_mod_cast hk)

theorem weight_pos {M l : ℕ} (r : ℕ) (hl : l ≤ M) : 0 < weight r M l :=
  div_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hl)) (denom_pos ..)) (denom_pos ..)

private theorem log_weight {M l : ℕ} (r : ℕ) (hl : l ≤ M) :
    log (weight r M l) = -log (l.factorial:ℝ) +
      (r-1:ℝ) * (log ((M-l).factorial:ℝ) - log (M.factorial:ℝ)) := by
  have ch : (M.choose l:ℝ) * l.factorial * (M-l).factorial = M.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have cp : 0 < (M.choose l:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have fp (k : ℕ) : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ce := congrArg log ch
  rw [log_mul (mul_pos cp (fp _)).ne' (fp _).ne', log_mul cp.ne' (fp _).ne'] at ce
  rw [weight, log_div (mul_pos cp (denom_pos ..)).ne' (denom_pos ..).ne',
    log_mul cp.ne' (denom_pos ..).ne', denom, denom, log_pow, log_pow]
  linarith

private theorem ratio (x M : ℝ) (hm : 0 < M) :
    M * (x/M * log (x/M)) = x * log x - x * log M := by
  by_cases hx : x = 0
  · simp [hx]
  rw [log_div hx hm.ne']
  field_simp

private theorem identity (r l M : ℝ) (hm : 0 < M) :
    M * (Rate.rate r 0 (l/M) - r * log M * (l/M)) =
    -main l + (r-1) * (main (M-l) - main M) := by
  have b := ratio (M-l) M hm
  rw [sub_div,div_self hm.ne'] at b
  have a := ratio l M hm
  unfold Rate.rate main
  have h : M * (l/M) = l := mul_div_cancel₀ _ hm.ne'
  linear_combination -a + (r-1)*b + (r-r*log M)*h

theorem weight_error (r n l : ℕ) (hl : l ≤ n+1) :
    |log (weight r (n+1) l) - size n * baseScore r n (l / size n)| ≤
      (1 + 2 * |(r:ℝ)-1|) * (1 + log (size n)) := by
  have hm : 1 ≤ size n := by simp [size]
  have h1 := fac_bd l _ hl hm
  have h2 := fac_bd _ _ (Nat.sub_le (n+1) l) hm
  have h3 := fac_bd _ _ (le_refl (n+1)) hm
  rw [log_weight r hl, baseScore, identity _ _ _ (size_pos n),
    show size n - (l:ℝ) = ((n+1-l:ℕ):ℝ) from (Nat.cast_sub hl).symm]
  let d := fun k : ℕ => log (k.factorial:ℝ) - main k
  calc
    _ = |-d l + ((r:ℝ)-1) * (d (n+1-l) - d (n+1))| := by
      unfold d size
      congr 1
      ring
    _ ≤ |d l| + |(r:ℝ)-1| * (|d (n+1-l)| + |d (n+1)|) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_neg,abs_mul]
      gcongr
      exact abs_sub ..
    _ ≤ (1 + log (size n)) + |(r:ℝ)-1| * ((1 + log (size n)) + (1 + log (size n))) :=
      add_le_add h1 (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (abs_nonneg _))
    _ = _ := by ring

theorem weight_uniform (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l ≤ n+1,
      |log (weight r (n+1) l) - size n * baseScore r n (l / size n)| ≤ size n * ε := by
  have hs : Tendsto (fun n => log (size n) / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp size_atTop
  have h := (size_atTop.inv_tendsto_atTop.add hs).const_mul (1 + 2 * |(r:ℝ)-1|)
  simp only [add_zero,mul_zero] at h
  filter_upwards [h.eventually_lt_const he] with n hn l hl
  apply (weight_error r n l hl).trans
  rw [mul_comm (size n), ← div_le_iff₀ (size_pos n), mul_div_assoc,add_div,one_div]
  exact hn.le

theorem factorial_gap (n : ℕ) :
    -(n:ℝ) ≤ log (n.factorial:ℝ) - n*log n ∧
      log (n.factorial:ℝ) - n*log n ≤ 0 := by
  have h := (fac n).1
  unfold main at h
  have p : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have u := log_le_log p (Nat.cast_le (α := ℝ) |>.mpr (Nat.factorial_le_pow n))
  rw [Nat.cast_pow,log_pow] at u
  exact ⟨by linarith,sub_nonpos.mpr u⟩

end IsingGraphCovers.Residual
