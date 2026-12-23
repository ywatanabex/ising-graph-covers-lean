module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

/-! Paper V, C(a): stability of simple zeros by a contraction on a small closed disc. -/
public section
open Filter Topology Metric Set
open scoped NNReal
namespace IsingGraphCovers.PaperV

private theorem local_root {f : ℂ → ℂ} {z a : ℂ} {r : ℝ} (hr : 0 < r) (ha : a ≠ 0)
    (hd : ∀ x ∈ closedBall z r, DifferentiableAt ℂ f x)
    (hb : ∀ x ∈ closedBall z r, dist a (deriv f x) < ‖a‖ / 2)
    (hv : ‖f z / a‖ < r/2) :
    ∃ y ∈ closedBall z r, f y = 0 ∧ deriv f y ≠ 0 ∧
      ∀ w ∈ closedBall z r, f w = 0 → w = y := by
  let T (x : ℂ) := x - f x / a
  have hT (x : ℂ) (hx : x ∈ closedBall z r) :
      HasDerivAt T (1 - deriv f x / a) x :=
    (hasDerivAt_id' x).sub ((hd x hx).hasDerivAt.div_const a)
  have hbound (x : ℂ) (hx : x ∈ closedBall z r) : ‖deriv T x‖ ≤ 1/2 := by
    rw [(hT x hx).deriv, show 1 - deriv f x / a = (a - deriv f x) / a by field_simp,
      norm_div, div_le_iff₀ (norm_pos_iff.mpr ha), ← dist_eq_norm]
    linarith [hb x hx]
  have lip (x y : ℂ) (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
      dist (T x) (T y) ≤ 1/2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hT w hw).differentiableAt) hbound hy hx
  have hz := mem_closedBall_self (x := z) hr.le
  have maps : MapsTo T (closedBall z r) (closedBall z r) := by
    intro x hx
    have htz : dist (T z) z < r/2 := by simpa [T, dist_eq_norm] using hv
    apply mem_closedBall.mpr
    linarith [dist_triangle (T x) (T z) z, lip x z hx hz, mem_closedBall.mp hx]
  have hc : ContractingWith (1/2 : ℝ≥0) (maps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.val) (T y.val) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    simpa using lip x y x.property y.property
  obtain ⟨y,hy,fy,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps hc hz (edist_ne_top _ _)
  have eq : T y = y := fy
  refine ⟨y,hy,by simpa [T, ha] using eq, ?_, ?_⟩
  · intro he
    have b := hb y hy
    rw [he, dist_zero_right] at b
    linarith [norm_nonneg a]
  · intro w hw fw
    have b := lip w y hw hy
    rw [eq, show T w = w by simp [T, fw]] at b
    exact dist_le_zero.mp (by linarith)

variable {ι : Type} {l : Filter ι} {Q : ι → ℂ → ℂ} {F : ℂ → ℂ}
    {U : Set ℂ}

/-- Every sufficiently small fixed disc about a simple limit zero eventually
contains exactly one zero, itself simple. -/
theorem simple_zero (ho : IsOpen U) (h : TendstoLocallyUniformlyOn Q F l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U) (hf : DifferentiableOn ℂ F U)
    {z : ℂ} (hz : z ∈ U) (hv : F z = 0) (ha : deriv F z ≠ 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r ≤ δ → ∀ᶠ i in l,
      ∃ y ∈ closedBall z r, Q i y = 0 ∧ deriv (Q i) y ≠ 0 ∧
        ∀ w ∈ closedBall z r, Q i w = 0 → w = y := by
  have hp := norm_pos_iff.mpr ha
  obtain ⟨s,hs,hs'⟩ := tendstoLocallyUniformlyOn_iff.mp (h.deriv hd ho)
    (‖deriv F z‖/4) (by positivity) z hz
  rw [ho.nhdsWithin_eq hz] at hs
  have hc := (hf.deriv ho).continuousOn.continuousAt (ho.mem_nhds hz)
  have hb := hc.preimage_mem_nhds (ball_mem_nhds (deriv F z)
    (show 0 < ‖deriv F z‖/4 by positivity))
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds hz) (inter_mem hs hb))
  refine ⟨δ,hδ,fun r hr hrδ => ?_⟩
  have ht := (h.tendsto_at hz).div_const (deriv F z)
  rw [hv, zero_div] at ht
  filter_upwards [hd, hs', ht.eventually (ball_mem_nhds _ (half_pos hr))] with i hi hi' hv'
  have sub := (closedBall_subset_closedBall hrδ).trans hsub
  apply local_root hr ha (fun x hx => hi.differentiableAt (ho.mem_nhds (sub hx).1))
  · intro x hx
    have h₁ := mem_ball.mp (sub hx).2.2
    rw [dist_comm] at h₁
    have h₂ : dist (deriv F x) (deriv (Q i) x) < ‖deriv F z‖/4 := hi' x (sub hx).2.1
    linarith [dist_triangle (deriv F z) (deriv F x) (deriv (Q i) x)]
  · simpa [mem_ball] using hv'

theorem no_extra_zeros (ho : IsOpen U) (h : TendstoLocallyUniformlyOn Q F l U)
    (hf : ContinuousOn F U) {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ U)
    (hne : ∀ z ∈ K, F z ≠ 0) : ∀ᶠ i in l, ∀ z ∈ K, Q i z ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn (hf.mono hs).norm
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp h K hs hk
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ‖F x‖ (norm_pos_iff.mpr (hne x hx))]
    with i hi z hz he
  have b := hi z hz
  rw [he, dist_zero_right] at b
  exact b.not_ge (hmin hz)

/-- Fixed-disc matching for any finite list of simple limit zeros. The
neighbourhoods may be arbitrarily small; no ordering of equal radii is used. -/
theorem fixed_disc (ho : IsOpen U) (h : TendstoLocallyUniformlyOn Q F l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U) (hf : DifferentiableOn ℂ F U)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ U)
    {J : Type} [Finite J] (z : J → ℂ) (V : J → Set ℂ)
    (hv : ∀ j, V j ∈ 𝓝 (z j)) (hsub : ∀ j, V j ⊆ K)
    (hsep : ∀ j k, ∀ w ∈ V j, w ∈ V k → j = k)
    (hz : ∀ j, F (z j) = 0 ∧ deriv F (z j) ≠ 0)
    (hall : ∀ w ∈ K, F w = 0 → ∃ j, w = z j) :
    ∀ᶠ i in l, (∀ j, ∃ y ∈ V j, Q i y = 0 ∧ deriv (Q i) y ≠ 0 ∧
      ∀ w ∈ V j, Q i w = 0 → w = y) ∧ (∀ w ∈ K, Q i w = 0 → ∃ j, w ∈ V j) := by
  have localize (j : J) : ∃ r > 0, closedBall (z j) r ⊆ V j ∧ ∀ᶠ i in l,
      ∃ y ∈ closedBall (z j) r, Q i y = 0 ∧ deriv (Q i) y ≠ 0 ∧
        ∀ w ∈ closedBall (z j) r, Q i w = 0 → w = y := by
    obtain ⟨δ,hδ,ht⟩ := simple_zero ho h hd hf
      (hs (hsub j (mem_of_mem_nhds (hv j)))) (hz j).1 (hz j).2
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (hv j)
    exact ⟨min r δ,lt_min hr hδ,(closedBall_subset_closedBall (min_le_left _ _)).trans hr',
      ht _ (lt_min hr hδ) (min_le_right _ _)⟩
  choose r hr hb he using localize
  have avoid := no_extra_zeros ho h hf.continuousOn
    (hk.diff (isOpen_iUnion fun j => isOpen_ball (x := z j) (ε := r j)))
    (fun _ hw => hs hw.1) (by
      intro w hw fw
      obtain ⟨j,rfl⟩ := hall w hw.1 fw
      exact hw.2 (mem_iUnion.mpr ⟨j,mem_ball_self (hr j)⟩))
  filter_upwards [avoid, eventually_all.mpr he] with i hi hi'
  have cover (w : ℂ) (hw : w ∈ K) (fw : Q i w = 0) : ∃ j, w ∈ closedBall (z j) (r j) := by
    have hmem : w ∈ ⋃ j, ball (z j) (r j) := by
      by_contra hm
      exact hi w ⟨hw,hm⟩ fw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
    exact ⟨j,ball_subset_closedBall hj⟩
  constructor
  · intro j
    obtain ⟨y,hy,fy,dy,uniq⟩ := hi' j
    refine ⟨y,hb j hy,fy,dy,fun w hw fw => ?_⟩
    obtain ⟨k,hk'⟩ := cover w (hsub j hw) fw
    obtain rfl := hsep j k w hw (hb k hk')
    exact uniq w hk' fw
  · intro w hw fw
    obtain ⟨j,hj⟩ := cover w hw fw
    exact ⟨j,hb j hj⟩

/-- No tie-breaking assumption on the nearest zeros. -/
theorem nearest_limit (ho : IsOpen U) (h : TendstoLocallyUniformlyOn Q F l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U) (hf : DifferentiableOn ℂ F U)
    {z : ℂ} (hu : closedBall (0 : ℂ) ‖z‖ ⊆ U)
    (hv : F z = 0) (ha : deriv F z ≠ 0) (hmin : ∀ w, F w = 0 → ‖z‖ ≤ ‖w‖)
    (w : ι → ℂ) (hw : ∀ᶠ i in l, Q i (w i) = 0 ∧ ∀ y, Q i y = 0 → ‖w i‖ ≤ ‖y‖) :
    Tendsto (fun i => ‖w i‖) l (𝓝 ‖z‖) := by
  obtain ⟨δ,hδ,hs⟩ := simple_zero ho h hd hf (hu (by simp [mem_closedBall])) hv ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn := no_extra_zeros ho h hf.continuousOn (isCompact_closedBall 0 (‖z‖ - ε))
    ((closedBall_subset_closedBall (sub_le_self _ hε.le)).trans hu) (by
      intro x hx he
      simp only [mem_closedBall, dist_zero_right] at hx
      linarith [hmin x he])
  filter_upwards [hw, hn, hs (min δ (ε/2)) (lt_min hδ (half_pos hε)) (min_le_left _ _)]
    with i hi hn' hy
  obtain ⟨y,hy,fy,_⟩ := hy
  have lb : w i ∉ closedBall 0 (‖z‖ - ε) := fun hm => hn' _ hm hi.1
  simp only [mem_closedBall, dist_zero_right, not_le] at lb
  have ub := (mem_closedBall.mp hy).trans (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hi.2 y fy, norm_sub_norm_le y z,
    show ‖y-z‖ ≤ ε/2 by rwa [← dist_eq_norm]]

end IsingGraphCovers.PaperV
