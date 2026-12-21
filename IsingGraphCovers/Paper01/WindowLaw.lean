module
public import IsingGraphCovers.Paper01.Transfer
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble.Peaks
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {c : ℕ → ℝ} {l h θ : ℝ}

variable {q : ℕ → ℝ}

/-- Replacing each pressure by the phase on its side of the cut. -/
private theorem step_average {N : ℕ} [NeZero N] {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : Ensemble N Ω) (r θ a b : ℝ) (hr : A.eventMass r (A.region (Ioi θ)) = 1/2) :
    (∑ i, A.prob r i * (if θ < A.pressure i then b else a)) = (a+b)/2 := by
  classical
  let S := A.region (Ioi θ)
  have ha : A.eventMass r Sᶜ = 1/2 := by
    change A.eventMass r S = _ at hr
    linarith [A.eventMass_add_compl S r]
  calc
    _ = (∑ i ∈ S, A.prob r i * b) + ∑ i ∈ Sᶜ, A.prob r i * a := by
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_left (mem_Ioi.mp (A.mem_region.mp hi))]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_right (fun h : θ < A.pressure i => (Finset.mem_compl.mp hi) (A.mem_region.mpr h))]
    _ = A.eventMass r S * b + A.eventMass r Sᶜ * a := by
      simp only [eventMass, Finset.sum_mul]
    _ = _ := by rw [ha]; unfold S; rw [hr]; ring

/-- Continuity is required only at the two phases. This also handles other
thresholds and the discontinuous test used for the logistic window. -/
theorem center_test (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {f : ℝ → ℝ} (fl : ContinuousAt f l) (fh : ContinuousAt f h)
    {C : ℝ} (bound : ∀ n i, |f ((B n).pressure i)| ≤ C) :
    Tendsto (fun n => (B n).observe (q n) f) atTop (𝓝 ((f l + f h)/2)) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  obtain ⟨a,ha,hl⟩ := Metric.continuousAt_iff.mp fl _ he
  obtain ⟨b,hb,hh⟩ := Metric.continuousAt_iff.mp fh _ he
  let d := min (min a b) (min (θ-l) (h-θ))
  have hd : 0 < d := lt_min (lt_min ha hb) (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  let D := |C|+|f l|+|f h|
  let S := {x : ℝ | d ≤ |x-l| ∧ d ≤ |x-h|}
  have tail := ((H.concentrate (H.location ht hq) hd).mul_const D).eventually
    (gt_mem_nhds (show 0*D < ε/2 by simpa using he))
  filter_upwards [tail,hq] with n hout hn
  let A := B n
  let T := A.region S
  let g := fun i => if θ < A.pressure i then f h else f l
  have control (i : X n) :
      |f (A.pressure i) - g i| ≤ ε/2 + (if i ∈ T then D else 0) := by
    by_cases hi : i ∈ T
    · rw [ite_eq_left hi]
      have hfi : |f (A.pressure i)| ≤ |C| := (bound n i).trans (le_abs_self C)
      apply (abs_sub _ _).trans
      unfold g D
      split <;> linarith [abs_nonneg (f l),abs_nonneg (f h)]
    rw [ite_eq_right hi, add_zero]
    have ho : ¬ (d ≤ |A.pressure i-l| ∧ d ≤ |A.pressure i-h|) := fun hx => hi (A.mem_region.mpr hx)
    rw [not_and_or] at ho
    rcases ho with left | right
    · have near := lt_of_not_ge left
      have side : A.pressure i ≤ θ := by
        have : d ≤ θ-l := (min_le_right ..).trans (min_le_left ..)
        linarith [(abs_lt.mp near).2]
      simp only [g,ite_eq_right (not_lt.mpr side)]
      rw [← Real.dist_eq]
      apply le_of_lt
      apply hl
      rw [Real.dist_eq]
      exact near.trans_le ((min_le_left ..).trans (min_le_left ..))
    · have near := lt_of_not_ge right
      have side : θ < A.pressure i := by
        have : d ≤ h-θ := (min_le_right ..).trans (min_le_right ..)
        linarith [(abs_lt.mp near).1]
      simp only [g,ite_eq_left side]
      rw [← Real.dist_eq]
      apply le_of_lt
      apply hh
      rw [Real.dist_eq]
      exact near.trans_le ((min_le_left ..).trans (min_le_right ..))
  change A.eventMass (q n) T * D < ε/2 at hout
  change dist (A.observe (q n) f) _ < ε
  rw [Real.dist_eq, ← step_average A (q n) θ (f l) (f h) hn]
  change |(∑ i, A.prob (q n) i * f (A.pressure i)) - ∑ i, A.prob (q n) i * g i| < ε
  rw [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..) ?_
  calc
    _ ≤ ∑ i, (A.prob (q n) i * (ε/2) + if i ∈ T then A.prob (q n) i * D else 0) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,abs_mul,abs_of_pos (A.prob_pos ..)]
      have := mul_le_mul_of_nonneg_left (control i) (A.prob_pos (q n) i).le
      simpa only [mul_add, mul_ite, mul_zero] using this
    _ = ε/2 + A.eventMass (q n) T * D := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, A.sum_prob, one_mul,
        ← Finset.sum_filter]
      simp [eventMass,Finset.sum_mul]
    _ < ε := by linarith

theorem equal_limit (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (B n).observe (q n) f) atTop (𝓝 ((f l + f h)/2)) := by
  obtain ⟨C,hC,hb⟩ := H.bounded
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-C) C) hf.continuousOn
  exact H.center_test ht hq hf.continuousAt hf.continuousAt (C := D) fun n i =>
    hd _ (abs_le.mp (hb n i))

/-- The actual half-probability tilt, shifted by s/M. -/
theorem window (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    (s : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (B n).observe (q n + s / size n) f) atTop
      (𝓝 ((f l + exp (s*(h-l)) * f h) / (1 + exp (s*(h-l))))) :=
  two_phase_window B q l h (H.equal_limit ht hq) s f hf


/-- The threshold used to *observe* the window need not be the one
used to *center* it. -/
theorem logistic (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {τ : ℝ} (hu : τ ∈ Ioo l h) (s : ℝ) :
    Tendsto (fun n => (B n).eventMass (q n + s / size n) ((B n).region (Ioi τ))) atTop
      (𝓝 (exp (s*(h-l)) / (1 + exp (s*(h-l))))) := by
  let f := fun x : ℝ => if τ < x then (1:ℝ) else 0
  have fl : ContinuousAt f l := by
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [gt_mem_nhds hu.1] with x hx
    simp [f, not_lt.mpr (show x ≤ τ from le_of_lt hx)]
  have fh : ContinuousAt f h := by
    apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [lt_mem_nhds hu.2] with x hx
    simp [f, show τ < x from hx]
  let g := fun x : ℝ => exp (s*x)
  have gc : Continuous g := by unfold g; fun_prop
  obtain ⟨C,hC,hb⟩ := H.bounded
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-C) C) gc.continuousOn
  have bd (n : ℕ) (i : X n) : |g ((B n).pressure i) * f ((B n).pressure i)| ≤ D := by
    have hy : |g ((B n).pressure i)| ≤ D := hd _ (abs_le.mp (hb n i))
    unfold f
    split
    · rwa [mul_one]
    · rw [mul_zero,abs_zero]
      exact (abs_nonneg _).trans hy
  have top := H.center_test ht hq (gc.continuousAt.mul fl) (gc.continuousAt.mul fh) bd
  have bot := H.equal_limit ht hq g gc
  have E (n : ℕ) (v : ℝ) :
      (B n).eventMass v ((B n).region (Ioi τ)) = (B n).observe v f := by
    classical
    simp [eventMass, region, observe, Finset.sum_filter, f, mul_ite]
  simp_rw [E]
  unfold size
  simp_rw [observe_window]
  have iden : (g l * f l + g h * f h) / 2 / ((g l + g h)/2) =
      exp (s*(h-l)) / (1 + exp (s*(h-l))) := by
    simp only [g,f,ite_eq_right (not_lt.mpr hu.1.le),ite_eq_left hu.2,mul_zero,
      mul_one,zero_add,mul_sub,exp_sub]
    field_simp
  rw [← iden]
  exact top.div bot (by unfold g; positivity)

/-- Moving the threshold within the forbidden interval changes the center
by o(1/M), strictly smaller than the width of the coexistence window. -/
theorem threshold_stability (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {τ : ℝ} (hu : τ ∈ Ioo l h) {q' : ℕ → ℝ} (hq' : Half B τ q') :
    Tendsto (fun n => size n * (q' n - q n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun s hs => ?_
  have left : exp (-s*(h-l)) / (1 + exp (-s*(h-l))) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (sub_pos.mpr H.lt))]
  have right : 1/2 < exp (s*(h-l)) / (1 + exp (s*(h-l))) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [one_lt_exp_iff.mpr (mul_pos hs (sub_pos.mpr H.lt))]
  filter_upwards [H.strict hu,hq',(H.logistic ht hq hu (-s)).eventually (gt_mem_nhds left),
      (H.logistic ht hq hu s).eventually (lt_mem_nhds right)] with n hm hn hl hr
  have L : q n + -s / size n < q' n := hm.lt_iff_lt.mp (lt_of_lt_of_eq hl hn.symm)
  have R : q' n < q n + s / size n := hm.lt_iff_lt.mp (lt_of_eq_of_lt hn hr)
  rw [Real.dist_eq,sub_zero,abs_lt,mul_comm]
  constructor
  · exact (div_lt_iff₀ (size_pos n)).mp (by linarith)
  · exact (lt_div_iff₀ (size_pos n)).mp (by linarith)

end IsingGraphCovers.Ensemble.Peaks
