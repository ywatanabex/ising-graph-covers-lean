module
public import IsingGraphCovers.Paper04.LayerEntropy

/-! Rounding at the interior maximum costs only a bounded amount of log weight. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ}

def inner (x : ℝ) (n : ℕ) := ⌊size n*(1-x)⌋₊

theorem inner_bounds (j : Jump J x) (n : ℕ) :
    inner x n ≤ n+1 ∧ |share n (inner x n)-x| ≤ 1/size n := by
  have a := size_pos n
  have b : 0 < 1-x := by linarith [j.small.2]
  have c : (inner x n:ℝ) ≤ size n*(1-x) := Nat.floor_le (mul_pos a b).le
  have d := c.trans (mul_le_of_le_one_right a.le (sub_le_self 1 j.small.1.le))
  refine ⟨by unfold size at d; exact_mod_cast d,?_⟩
  have f : size n*(1-x) < (inner x n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [share,← mul_le_mul_iff_left₀ a,div_mul_cancel₀ _ a.ne',← abs_of_pos a,
    ← abs_mul,abs_of_pos a,sub_mul,sub_mul,div_mul_cancel₀ _ a.ne',abs_le]
  constructor <;> linarith

theorem inner_lim (j : Jump J x) :
    Tendsto (fun n => share n (inner x n)) atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (inner_bounds j n).2) (tendsto_const_nhds.div_atTop size_atTop))

theorem inner_cost (j : Jump J x) : ∃ C > (0:ℝ), ∀ᶠ n in atTop,
    size n * barrier x (share n (inner x n)) ≤ C := by
  have h : x ∈ Set.Ioo (0:ℝ) 1 := ⟨j.small.1,by linarith [j.small.2]⟩
  have d := (Rate.hasDerivAt_rate (r := 3) (c := Count.critical 3 x) h).const_sub
    (Rate.rate 3 (Count.critical 3 x) 1)
  obtain ⟨C,hC,bd⟩ := d.isBigO_sub.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [(inner_lim j).eventually bd.bound] with n hn
  change ‖barrier x (share n (inner x n)) - barrier x x‖ ≤ C * ‖share n (inner x n)-x‖ at hn
  rw [(j.optimal x (Set.Ioo_subset_Icc_self h)).2.mpr (.inl rfl),sub_zero,
    Real.norm_eq_abs,Real.norm_eq_abs] at hn
  rw [mul_comm,← le_div_iff₀ (size_pos n)]
  apply ((le_abs_self _).trans hn).trans
  rw [div_eq_mul_one_div C]
  exact mul_le_mul_of_nonneg_left (inner_bounds j n).2 hC.le

def power (J : ℝ) := 3*aTri (tanh J)/gain J
def unitScale (J : ℝ) (n : ℕ) := size n ^ power J
def offset (J x : ℝ) := log (x*(1-x)^2)/gain J
def lead (J x : ℝ) := 4*exp (aTri (tanh J)*offset J x)

theorem power_pos (H : Law J) (ht : 0 < tanh J) : 0 < power J :=
  div_pos (mul_pos (by norm_num) (aTri_pos ht)) H.count.ha

theorem scale_pos (J : ℝ) (n : ℕ) : 0 < unitScale J n := Real.rpow_pos_of_pos (size_pos n) _

theorem scale_top (hp : 0 < power J) : Tendsto (unitScale J) atTop atTop :=
  (tendsto_rpow_atTop hp).comp size_atTop

theorem scale_log (hp : 0 < power J) :
    Tendsto (fun n => log (size n)/unitScale J n) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp size_atTop

theorem scale_error (hp : 0 < power J) :
    Tendsto (fun n => overhead n/unitScale J n) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (scale_top hp)).add
    (scale_log hp)).const_mul 10
  simpa only [overhead,add_zero,mul_zero,mul_div_assoc,add_div] using h

end IsingGraphCovers.Tetrahedron
