module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

/-! Persistence of a simple zero. We use a contraction on a fixed disk,
so the input can be checked directly for a sequence of finite sums. -/
@[expose] public noncomputable section
namespace IsingGraphCovers
open Filter Metric Set
open scoped Topology NNReal

private theorem disk_zero {f : ℂ → ℂ} {z d : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : d ≠ 0) (hf : Differentiable ℂ f)
    (center : ‖f z / d‖ ≤ r / 2)
    (slope : ∀ w ∈ closedBall z r, dist d (deriv f w) ≤ ‖d‖ / 2) :
    (∃! w, w ∈ closedBall z r ∧ f w = 0) ∧ ∀ w ∈ closedBall z r, deriv f w ≠ 0 := by
  have hd' := norm_pos_iff.mpr hd
  let g := fun w => w - f w / d
  let K : ℝ≥0 := 1/2
  have k : (K : ℝ) = 1/2 := by simp [K]
  have dg (w : ℂ) : HasDerivAt g (1 - deriv f w / d) w :=
    (hasDerivAt_id' w).sub ((hf w).hasDerivAt.div_const d)
  have lip : LipschitzOnWith K g (closedBall z r) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun w _ => (dg w).differentiableAt) _ (convex_closedBall _ _)
    intro w hw
    rw [(dg w).deriv,← NNReal.coe_le_coe,k,coe_nnNorm]
    rw [show 1 - deriv f w/d = (d-deriv f w)/d by field_simp,
      norm_div,div_le_iff₀ hd',← dist_eq_norm]
    linarith [slope w hw]
  have cz := mem_closedBall_self (x := z) hr.le
  have maps : MapsTo g (closedBall z r) (closedBall z r) := by
    intro w hw
    rw [mem_closedBall]
    have ctrl := lip.dist_le_mul w hw z cz
    rw [k] at ctrl
    have mid : dist (g z) z ≤ r/2 := by simpa [g,dist_eq_norm] using center
    linarith [dist_triangle (g w) (g z) z,mem_closedBall.mp hw]
  have ctr : ContractingWith K (maps.restrict g (closedBall z r) (closedBall z r)) := by
    refine ⟨by norm_num [K], fun x y => ?_⟩
    exact lip x.property y.property
  obtain ⟨w,hw,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps ctr cz (edist_ne_top _ _)
  have eq : g w = w := hfix
  constructor
  · refine ⟨w,⟨hw,?_⟩,?_⟩
    · simpa [g,hd] using eq
    rintro y ⟨hy,hy'⟩
    have ey : g y = y := by simp [g,hy']
    have u := lip.dist_le_mul y hy w hw
    rw [eq,ey,k] at u
    exact dist_le_zero.mp (by linarith)
  intro y hy he
  have u := slope y hy
  rw [he,dist_zero_right] at u
  linarith

/-- For each sufficiently small fixed radius, all sufficiently late
approximants have exactly one zero in that disk, and it is simple. -/
theorem stable_simple_zero {F : ℕ → ℂ → ℂ} {D : ℂ → ℂ} {z : ℂ}
    (hf : ∀ n, Differentiable ℂ (F n))
    (hz : Tendsto (fun n => F n z) atTop (𝓝 0))
    (der : TendstoLocallyUniformly (fun n => deriv (F n)) D atTop)
    (hc : ContinuousAt D z) (hd : D z ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in atTop,
      (∃! w, w ∈ closedBall z r ∧ F n w = 0) ∧
      ∀ w ∈ closedBall z r, deriv (F n) w ≠ 0 := by
  have hp := norm_pos_iff.mpr hd
  have he : 0 < ‖D z‖ / 4 := by positivity
  obtain ⟨s,hs,hu⟩ := Metric.tendstoLocallyUniformly_iff.mp der _ he z
  obtain ⟨ρ,hρ,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (hc (ball_mem_nhds (D z) he)))
  refine ⟨ρ,hρ,fun r hr' => ?_⟩
  have hdiv : Tendsto (fun n => ‖F n z / D z‖) atTop (𝓝 0) := by
    simpa using (hz.div_const (D z)).norm
  filter_upwards [hu,hdiv.eventually_lt_const (half_pos hr'.1)] with n hn hmid
  apply disk_zero hr'.1 hd (hf n) hmid.le
  intro w hw
  obtain ⟨hw₁,hw₂⟩ := hr (closedBall_subset_closedBall hr'.2 hw)
  have hh : dist (D z) (D w) < ‖D z‖/4 := by rw [dist_comm]; exact hw₂
  linarith [hn w hw₁,dist_triangle (D z) (D w) (deriv (F n) w)]

theorem eventually_zero_free {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {K : Set ℂ}
    (hc : Continuous f) (hu : TendstoLocallyUniformly F f atTop)
    (hk : IsCompact K) (hn : ∀ z ∈ K, f z ≠ 0) :
    ∀ᶠ n in atTop, ∀ z ∈ K, F n z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with he|h
  · simp [he]
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn h hc.norm.continuousOn
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    (hu.tendstoLocallyUniformlyOn (s := K))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU _ (norm_pos_iff.mpr (hn z hz))]
    with n hn' w hw he
  have a := hn' w hw
  rw [he,dist_zero_right] at a
  exact a.not_ge (hmin hw)

end IsingGraphCovers
