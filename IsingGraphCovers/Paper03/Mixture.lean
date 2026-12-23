module
public import IsingGraphCovers.Paper03.Profiles

/-! Weak convergence in test coordinates. The index type can be the
entire family of continuous real test functions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Real Finset Filter Topology

theorem continuous_series {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ContinuousOn (fun y => ∑' j : ℕ, y j * (j:ℝ) * a j) space := by
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε,hε,sub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp ha (ε/2) (by positivity))
  refine ⟨fun y => ∑ j ∈ range N, y j * (j:ℝ) * a j, by fun_prop,fun y hy => sub ?_⟩
  have pos (j : ℕ) : 0 ≤ y j * j := mul_nonneg (hy.1 _) (Nat.cast_nonneg _)
  have H : Summable (fun j : ℕ => y j * (j:ℝ) * a j) := by
    apply ((summable_of_sum_le pos hy.2.2).mul_right (ε/2)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with j hj
    simp only [norm_eq_abs,abs_mul,abs_of_nonneg (pos j)]
    exact mul_le_mul_of_nonneg_left (by simpa using (hN j hj).le) (pos _)
  change dist _ _ < ε
  rw [dist_eq]
  refine lt_of_le_of_lt (b := ε/2) ?_ (by linarith)
  apply le_of_tendsto (Filter.Tendsto.sub H.hasSum (tendsto_const_nhds (x :=
    ∑ j ∈ range N, y j * (j:ℝ) * a j))).abs
  filter_upwards [eventually_ge_atTop (range N)] with s hs
  rw [← sum_sdiff hs,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ s \ range N, y j * (j:ℝ) * (ε/2) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul,abs_of_nonneg (pos j)]
      apply mul_le_mul_of_nonneg_left _ (pos _)
      simpa using (hN j (not_lt.mp (mt mem_range.mpr (mem_sdiff.mp hj).2))).le
    _ ≤ ε/2 := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) (hy.2.2 _)

theorem cost_continuous : ContinuousOn cost space := by
  apply (continuous_series (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr
  intro y hy
  apply tsum_congr
  intro j
  by_cases h : j = 0
  · simp [h,hy.2.1]
  simp [Function.comp,h]

variable {ι : Type}
def mixture (v : ℕ → ι → ℝ) (b : ι → ℝ) (y : ℕ → ℝ) (i : ι) :=
  b i + ∑' j : ℕ, y j * (j:ℝ) * (v j i - b i)

theorem mixture_continuous {v : ℕ → ι → ℝ} {b : ι → ℝ} (h : Tendsto v atTop (𝓝 b)) :
    ContinuousOn (mixture v b) space := by
  apply continuousOn_pi.mpr
  intro i
  exact continuousOn_const.add (continuous_series (by
    simpa using ((tendsto_pi_nhds.mp h i).sub (tendsto_const_nhds (x := b i)))))

theorem mixture_finite {n : ℕ} (hn : 0 < n) (v : ℕ → ι → ℝ) (b : ι → ℝ)
    (p : Nat.Partition n) (i : ι) :
    mixture v b (profile p) i = ∑ j ∈ p.parts.toFinset, profile p j * j * v j i := by
  have t : ∑ j ∈ p.parts.toFinset, profile p j * j = 1 := by
    simp only [profile,div_mul_eq_mul_div,← sum_div,← Nat.cast_mul,← Nat.cast_sum,mass]
    exact div_self (by positivity)
  rw [mixture,tsum_eq_sum (s := p.parts.toFinset) (fun j hj => by
    simp [profile, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)])]
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,t,one_mul,add_sub_cancel]

end IsingGraphCovers.Cycles
