module
public import IsingGraphCovers.Paper04.FourCount

/-! A matching lower coefficient for every macroscopic residual size. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ} {q : ℕ → ℝ}
theorem power_lt_one (H : Law J) (ht : 0 < tanh J) : power J < 1 :=
  (div_lt_one H.count.ha).mpr (aK4_gt_three_aTri ht (tanh_lt_one J))

theorem scale_small (H : Law J) (ht : 0 < tanh J) :
    Tendsto (fun n => unitScale J n / size n) atTop (𝓝 0) := by
  have a := ((tendsto_rpow_atTop (sub_pos.mpr (power_lt_one H ht))).comp
    size_atTop).inv_tendsto_atTop
  refine a.congr fun n => ?_
  simp only [Pi.inv_apply,Function.comp_apply,← rpow_neg (size_pos n).le,neg_sub,
    rpow_sub_one (size_pos n).ne',unitScale]


theorem Law.triangle_lower (H : Law J) (ht : 0 < tanh J) (hx : x < 1)
    (hu : Tendsto (fun n => q n-reference J x n) atTop (𝓝 0))
    {h : ℕ → ℕ} (hh : Tendsto (fun n => share n (h n)) atTop (𝓝 x)) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (lead J x)) ∧ ∀ᶠ n in atTop,
      0 < rest J (h n) (q n) ∧ b n ≤ log (rest J (h n) (q n))/unitScale J n := by
  let D := fun n => exp (aTri (tanh J)*q n)
  let k := fun n => ⌊D n⌋₊
  let L := exp (aTri (tanh J)*offset J x)
  have hp := power_pos H ht
  have top := scale_top hp
  have d : Tendsto (fun n => D n / unitScale J n) atTop (𝓝 L) := by
    have a := ((hu.add_const (offset J x)).const_mul (aTri (tanh J))).rexp
    rw [zero_add] at a
    exact a.congr fun n => (normalize_triangle_weight H x (q n) n).symm
  have dt : Tendsto D atTop atTop := by
    refine (top.atTop_mul_pos (show 0 < L from exp_pos _) d).congr fun n => ?_
    exact mul_div_cancel₀ _ (scale_pos J n).ne'
  have t : Tendsto (fun n => (k n:ℝ)/unitScale J n) atTop (𝓝 L) := by
    have a := (tendsto_nat_floor_div_atTop.comp dt).mul d
    rw [one_mul] at a
    refine a.congr fun n => ?_
    change (k n:ℝ)/D n*(D n/unitScale J n) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ (exp_pos _).ne']
  have f : Tendsto (fun n => (h n:ℝ)/size n) atTop (𝓝 (1-x)) := by
    simpa [share] using hh.const_sub 1
  have pos := sub_pos.mpr hx
  have rel : Tendsto (fun n => 6*(k n:ℝ)/(h n:ℝ)) atTop (𝓝 0) := by
    have r := (((t.const_mul 6).mul (scale_small H ht)).div f pos.ne')
    rw [mul_zero,zero_div] at r
    refine r.congr fun n => ?_
    simp only [Pi.div_apply,← mul_div_assoc,div_mul_cancel₀ _ (scale_pos J n).ne',
      div_div_div_cancel_right₀ (size_pos n).ne']
  have big : Tendsto (fun n => (h n:ℝ)) atTop atTop := by
    refine (size_atTop.atTop_mul_pos pos f).congr fun n => ?_
    exact mul_div_cancel₀ _ (size_pos n).ne'
  have err : Tendsto (fun n => log (h n:ℝ)/unitScale J n) atTop (𝓝 0) := by
    have a := ((f.log pos.ne').div_atTop top).add (scale_log hp)
    rw [zero_add] at a
    refine a.congr' ?_
    filter_upwards [big.eventually (eventually_gt_atTop 0)] with n hn
    rw [log_div hn.ne' (size_pos n).ne',← add_div,sub_add_cancel]
  have lg := (rel.const_sub 1).log (by norm_num : (1:ℝ)-0 ≠ 0)
  rw [sub_zero,log_one] at lg
  have y := ((t.const_mul 4).add ((t.const_mul 6).mul lg)).sub
    (((tendsto_const_nhds (x := (4:ℝ))).div_atTop top).add (err.const_mul 16))
  rw [mul_zero,add_zero,mul_zero,add_zero,sub_zero] at y
  refine ⟨_,y,?_⟩
  filter_upwards [dt.eventually (eventually_ge_atTop 1),big.eventually (eventually_ge_atTop 10),
    rel.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hd hm hr
  have hk : 0 < k n := Nat.le_floor (by norm_num; exact hd)
  have hq : 0 ≤ q n := nonneg_of_mul_nonneg_right
    (one_le_exp_iff.mp hd) (aTri_pos ht)
  have few : 6*k n+5 ≤ h n := by
    have z := (div_lt_iff₀ (by linarith : (0:ℝ) < h n)).mp hr
    exact_mod_cast (by linarith : (6:ℝ)*k n+5 ≤ h n)
  obtain ⟨a,l⟩ := FourFaces.log_lower H ht hq few hk (Nat.floor_le (exp_pos _).le)
  refine ⟨a,le_trans ?_ (div_le_div_of_nonneg_right l (scale_pos J n).le)⟩
  exact le_of_eq (by ring)

end IsingGraphCovers.Tetrahedron
