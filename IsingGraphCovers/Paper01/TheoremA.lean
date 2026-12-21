module
public import IsingGraphCovers.Paper01.Counts
public import IsingGraphCovers.Paper01.WindowLaw

/-! From the count in A(a) to the forbidden interval A(c) and
finite-size coexistence A(d), with no moving-tilt LDP hypothesis. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)]
variable [∀ n, Nonempty (X n)] {B : ∀ n, Ensemble (n+1) (X n)}
  {r a pB : ℝ} {u : ∀ n, X n → ℝ}

namespace Count

/-- A window about any maximizer has subexponential probability. -/
theorem peak_band (H : Count B r a pB u) {k y : ℝ} (hy : y ∈ Icc (0:ℝ) 1)
    (best : ∀ x ∈ Icc (0:ℝ) 1, Rate.rate r k x ≤ Rate.rate r k y)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, exp (size n * (-ε)) ≤
      (B n).eventMass (tilt r a k n) (band u n y) := by
  filter_upwards [H.compare_set k he] with n hn
  have h := hn y hy Finset.univ 0 fun i _ => sub_nonpos.mpr (best _ (H.unit n i))
  rw [mass_univ, zero_add] at h
  rw [mul_neg,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rwa [mul_comm]

/-- The only analytic input beyond the count is the equality set of the
maximization problem. -/
theorem of_maxima (H : Count B r a pB u) {k x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (best : ∀ y ∈ Icc (0:ℝ) 1, Rate.rate r k y ≤ Rate.rate r k 1 ∧
      (Rate.rate r k y = Rate.rate r k 1 ↔ y = x ∨ y = 1)) :
    Peaks B (tilt r a k) (pB+a*x) (pB+a) := by
  have ha := H.ha
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have hc : Continuous (Rate.rate r k) := by
    have hf : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
    exact (((continuous_const.mul continuous_id).sub continuous_mul_log).add
      (continuous_const.mul (continuous_mul_log.comp hf))).add (continuous_const.mul continuous_id)
  constructor
  · exact add_lt_add_right (mul_lt_of_lt_one_right ha hx.2) pB
  · refine ⟨|pB|+a, by positivity, fun n i => ?_⟩
    rw [H.pressure]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (mul_nonneg ha.le (H.unit n i).1)]
    exact add_le_add le_rfl (mul_le_of_le_one_right ha.le (H.unit n i).2)
  · intro p hp d hd ε he
    obtain ⟨y,hy,hp',htie⟩ : ∃ y ∈ Icc (0:ℝ) 1, p = pB+a*y ∧
        Rate.rate r k y = Rate.rate r k 1 := by
      rcases hp with hl | hh
      · exact ⟨x,hx',hl,(best x hx').2.mpr (.inl rfl)⟩
      · exact ⟨1,h1,by simpa using hh,rfl⟩
    have opt (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) := (best z hz).1.trans_eq htie.symm
    filter_upwards [H.peak_band hy opt he, width_vanish.eventually_lt_const (div_pos hd ha)]
      with n hn hw
    apply hn.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ((B n).prob_pos ..).le)
    intro i hi
    apply (B n).mem_region.mpr
    change |(B n).pressure i-p| < d
    rw [H.pressure,hp',add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha,mul_comm]
    exact (lt_div_iff₀ ha).mp (lt_of_le_of_lt (Finset.mem_filter.mp hi).2 hw)
  intro d hd
  let K := Icc (0:ℝ) 1 ∩ {y : ℝ | d ≤ |pB+a*y-(pB+a*x)| ∧ d ≤ |pB+a*y-(pB+a)|}
  have compact : IsCompact K := isCompact_Icc.inter_right
    ((isClosed_le continuous_const (by fun_prop : Continuous fun y : ℝ => |pB+a*y-(pB+a*x)|)).inter
     (isClosed_le continuous_const (by fun_prop : Continuous fun y : ℝ => |pB+a*y-(pB+a)|)))
  have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, Rate.rate r k y - Rate.rate r k 1 ≤ -δ := by
    rcases K.eq_empty_or_nonempty with he | hn
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨z,hz,hm⟩ := compact.exists_isMaxOn hn hc.continuousOn
    have lt : Rate.rate r k z < Rate.rate r k 1 := by
      refine lt_of_le_of_ne (best z hz.1).1 (fun e => ?_)
      rcases (best z hz.1).2.mp e with he | he
      · have hz' : d ≤ |pB+a*z-(pB+a*x)| := hz.2.1
        simp [he, hd.not_ge] at hz'
      · have hz' : d ≤ |pB+a*z-(pB+a)| := hz.2.2
        simp [he, hd.not_ge] at hz'
    refine ⟨_,sub_pos.mpr lt,fun y hy => ?_⟩
    linarith [show Rate.rate r k y ≤ Rate.rate r k z from hm hy]
  obtain ⟨δ,hδ,hgap⟩ := gap
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [H.compare_set k (half_pos hδ)] with n hn
  refine (hn 1 h1 _ (-δ) ?_).trans ?_
  · intro i hi
    apply hgap _ ⟨H.unit n i, ?_⟩
    have hi' := (B n).mem_region.mp hi
    rw [H.pressure] at hi'
    exact hi'
  · rw [show -δ+δ/2 = -(δ/2) by ring]
    exact mul_le_of_le_one_right (exp_pos _).le ((B n).eventMass_le_one ..)

def critical (r x : ℝ) := log x + (r-1) * log (1-x)

/-- No probability statement at a nonzero tilt is assumed. -/
theorem peaks (H : Count B r a pB u) (hr : 1 < r)
    {x : ℝ} (hx : x ∈ Ioo 0 (1/r)) (root : log x = r * (x-1)) :
    Peaks B (tilt r a (critical r x)) (pB+a*x) (pB+a) := by
  have hx1 := hx.2.trans ((div_lt_one (by linarith : 0 < r)).mpr hr)
  refine H.of_maxima ⟨hx.1.le,hx1⟩ ?_
  have eq : r + critical r x = Phase.slope r x := by
    rw [critical,Phase.slope,root]
    have : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    field_simp
    ring
  intro y hy
  simp only [Rate.rate_eq_objective,eq]
  exact Phase.two_maxima hr hx root y hy

/-- Theorem A(c) in the normalized variable, uniformly over all real powers. -/
theorem unreachable (H : Count B r a pB u) (hr : 1 < r)
    {x : ℝ} (hx : x ∈ Ioo 0 (1/r)) (root : log x = r * (x-1))
    {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ioo x 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q : ℝ,
      (B n).eventMass q ((B n).region {p | (p-pB)/a ∈ K}) ≤ exp (size n * (-δ)) := by
  have ha := H.ha
  have compact : IsCompact {p : ℝ | (p-pB)/a ∈ K} := by
    convert hK.image (show Continuous (fun t => pB+a*t) by fun_prop) using 1
    ext p
    constructor
    · exact fun h => ⟨_,h,by dsimp; rw [mul_div_cancel₀ _ ha.ne']; ring⟩
    · rintro ⟨y,hy,rfl⟩
      simpa [ha.ne'] using hy
  apply (H.peaks hr hx root).avoid compact
  intro p hp
  have h := hk (show (p-pB)/a ∈ K from hp)
  constructor
  · linarith [(lt_div_iff₀ ha).mp h.1]
  · linarith [(div_lt_one ha).mp h.2]

def cut (u : ∀ n, X n → ℝ) (θ : ℝ) (n : ℕ) : Finset (X n) :=
  Finset.univ.filter fun i => θ < u n i

omit [∀ n, Nonempty (X n)] in
theorem cut_eq (H : Count B r a pB u) (θ : ℝ) (n : ℕ) :
    cut u θ n = (B n).region (Ioi (pB+a*θ)) := by
  ext i
  simp [cut,H.pressure, H.ha]

/-- Theorem A(d) with the same center and window as in the paper. The
sequence is arbitrary on the initial finite set where the cut may be empty. -/
theorem coexistence (H : Count B r a pB u) (hr : 1 < r)
    {x : ℝ} (hx : x ∈ Ioo 0 (1/r)) (root : log x = r * (x-1))
    {θ : ℝ} (ht : θ ∈ Ioo x 1) :
    (∀ᶠ n in atTop, ∃! q : ℝ, (B n).eventMass q (cut u θ n) = 1/2) ∧
    ∃ q : ℕ → ℝ, (∀ᶠ n in atTop, (B n).eventMass (q n) (cut u θ n) = 1/2) ∧
      Tendsto (fun n => q n - ((r/a)*log (size n) + critical r x / a)) atTop (𝓝 0) ∧
      (∀ s : ℝ, ∀ f : ℝ → ℝ, Continuous f →
        Tendsto (fun n => ∑ i, (B n).prob (q n + s/size n) i * f (u n i)) atTop
          (𝓝 ((f x + exp (s*a*(1-x)) * f 1)/(1 + exp (s*a*(1-x)))))) ∧
      (∀ τ ∈ Ioo x 1, ∀ s : ℝ,
        Tendsto (fun n => (B n).eventMass (q n + s/size n) (cut u τ n)) atTop
          (𝓝 (exp (s*a*(1-x))/(1+exp (s*a*(1-x)))))) ∧
      (∀ τ ∈ Ioo x 1, ∀ q' : ℕ → ℝ, (∀ᶠ n in atTop, (B n).eventMass (q' n) (cut u τ n) = 1/2) →
        Tendsto (fun n => size n * (q' n - q n)) atTop (𝓝 0)) := by
  have ha := H.ha
  have hp := H.peaks hr hx root
  have inside (t : ℝ) (h : t ∈ Ioo x 1) : pB+a*t ∈ Ioo (pB+a*x) (pB+a) :=
    ⟨by linarith [mul_lt_mul_of_pos_left h.1 ha],by linarith [mul_lt_of_lt_one_right ha h.2]⟩
  have th := inside θ ht
  obtain ⟨q,hq⟩ := hp.centers th
  simp_rw [H.cut_eq]
  refine ⟨hp.unique th,q,hq,?_,?_,?_,?_⟩
  · have eq (n : ℕ) : r/a*log (size n) + critical r x/a = tilt r a (critical r x) n := by
      unfold tilt
      ring
    simp_rw [eq]
    exact hp.location th hq
  · intro s f hf
    let g := fun p => f ((p-pB)/a)
    have limit := hp.window th hq s g (by unfold g; fun_prop)
    have gx (t : ℝ) : g (pB+a*t) = f t := by simp [g,ha.ne']
    have gap : s*(pB+a-(pB+a*x)) = s*a*(1-x) := by ring
    have g1 : g (pB+a) = f 1 := by simpa using gx 1
    simp only [observe,H.pressure,gx,g1,gap] at limit
    exact limit
  · intro τ hτ s
    rw [show s*a*(1-x) = s*(pB+a-(pB+a*x)) by ring]
    exact hp.logistic th hq (inside τ hτ) s
  · intro τ hτ q' hq'
    exact hp.threshold_stability th hq (inside τ hτ) hq'

end Count
end IsingGraphCovers.Ensemble
