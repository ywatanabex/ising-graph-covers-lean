module
public import IsingGraphCovers.Paper01.LocalZeros

/-! Global lower bound on the height of the closest zero. A comparison
at a single shifted half-probability center handles the entire real axis.
The extra geometric input is l - L ≤ h - l for the pressure support [L,h]. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Metric Real
open scoped Topology
variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ensemble M Ω)

/-- Every upper cut is monotone, including empty or full cuts. -/
theorem cut_mono (θ : ℝ) : Monotone (fun q => A.eventMass q (A.region (Ioi θ))) := by
  classical
  intro p q hp
  let S := A.region (Ioi θ)
  have sep (i : Ω) (hi : i ∈ Sᶜ) (j : Ω) (hj : j ∈ S) :
      (q-p)*(A.pressure i - A.pressure j) ≤ 0 := by
    have lo : A.pressure i ≤ θ := le_of_not_gt fun he =>
      Finset.mem_compl.mp hi (A.mem_region.mpr he)
    have up := mem_Ioi.mp (A.mem_region.mp hj)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr (lo.trans up.le))
  have h := A.ratio Sᶜ S p q 0 sep
  have co (t : ℝ) : A.eventMass t Sᶜ = 1 - A.eventMass t S := by
    linarith [A.eventMass_add_compl S t]
  rw [mul_zero,exp_zero,one_mul,co,co] at h
  change A.eventMass p S ≤ A.eventMass q S
  nlinarith

/-- Rotating the characteristic function about a pressure midpoint. -/
theorem cosine_zero {z : ℂ} (hz : A.replica z = 0) (p : ℝ) :
    (∑ i, A.prob z.re i * cos ((M * z.im) * (A.pressure i - p))) = 0 := by
  let t := (M : ℝ) * z.im
  have h : A.scaledReplica z.re (t * Complex.I) = 0 := by
    apply (A.replica_zeros ..).mp
    have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have eq : (t : ℂ) * Complex.I / M = z.im * Complex.I := by
      unfold t
      push_cast
      field_simp
    rwa [eq,Complex.re_add_im]
  have rot : A.scaledReplica z.re (t * Complex.I) *
      Complex.exp ((-(t*p) : ℝ) * Complex.I) = 0 := by rw [h,zero_mul]
  unfold scaledReplica test at rot
  rw [Finset.sum_mul] at rot
  have re := congrArg Complex.re rot
  rw [Complex.re_sum] at re
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) re
  dsimp only
  rw [mul_assoc (A.prob z.re i : ℂ),← Complex.exp_add,show (t : ℂ) * Complex.I * A.pressure i +
      ((-(t*p) : ℝ) : ℂ) * Complex.I =
      ((t * (A.pressure i-p) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.mul_re,Complex.exp_ofReal_mul_I_re]
  simp [t]

/-- With all but ε of the pressure law in a radius-R interval, an arc
strictly shorter than a semicircle cannot contain a zero. -/
theorem arc_exclusion {z : ℂ} {b R p : ℝ} (hb : |M * z.im| ≤ b)
    (hr : b*R < π/2) (S : Finset Ω)
    (hs : ∀ i ∉ S, |A.pressure i - p| ≤ R)
    (small : A.eventMass z.re S < cos (b*R)/2) :
    A.replica z ≠ 0 := by
  classical
  intro hz
  let t := (M : ℝ)*z.im
  have hh (i : Ω) : A.prob z.re i * cos (b*R) -
      (if i ∈ S then A.prob z.re i * 2 else 0) ≤
      A.prob z.re i * cos (t * (A.pressure i-p)) := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi,← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (A.prob_pos ..).le
      linarith [cos_le_one (b*R),neg_one_le_cos (t*(A.pressure i-p))]
    rw [ite_eq_right hi,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (A.prob_pos ..).le
    rw [← cos_abs (t * _)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
    rw [abs_mul]
    exact mul_le_mul hb (hs i hi) (abs_nonneg _) ((abs_nonneg _).trans hb)
  have g := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_sub_distrib,← Finset.sum_mul, A.sum_prob,one_mul,
    ← Finset.sum_filter] at g
  have gy : cos (b*R) - A.eventMass z.re S * 2 ≤ 0 := by
    rw [← A.cosine_zero hz p]
    simpa [t,eventMass,Finset.sum_mul] using g
  linarith

namespace Peaks
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {c q : ℕ → ℝ} {l h θ L : ℝ}

/-- For each real tilt, one of two intervals carries almost the whole mass.
They meet at the lower phase l. No off-critical limit theorem is used. -/
theorem split_support (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {d ε : ℝ} (hd : 0 < d) (du : d < h-l) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : ℝ,
      (B n).eventMass u ((B n).region (Ioi (l+d))) < ε ∨
      (B n).eventMass u ((B n).region (Iic (l-d))) < ε := by
  classical
  have hp := sub_pos.mpr H.lt
  let s := log (ε/2) / (h-l)
  have odds : exp (s*(h-l))/(1+exp (s*(h-l))) < ε := by
    rw [show s*(h-l) = log (ε/2) from div_mul_cancel₀ _ hp.ne', exp_log (half_pos he)]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have low := (H.logistic ht hq (show l+d ∈ Ioo l h by
    constructor <;> linarith) s).eventually_lt_const odds
  let p := fun n => q n + s/size n
  have hc : Tendsto (fun n => p n - c n) atTop (𝓝 0) := by
    have t := (H.location ht hq).add (size_atTop.inv_tendsto_atTop.const_mul s)
    rw [mul_zero, add_zero] at t
    convert t using 1
    ext n
    dsimp [p]
    ring
  have high := (H.concentrate hc hd).eventually_lt_const he
  filter_upwards [low,high] with n hl hh u
  rcases le_total u (p n) with hu|hu
  · exact .inl (((B n).cut_mono _ hu).trans_lt hl)
  right
  have lo : (B n).eventMass (p n) ((B n).region (Iic (l-d))) < ε := by
    apply lt_of_le_of_lt _ hh
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ((B n).prob_pos ..).le)
    intro i hi
    have hi' := mem_Iic.mp ((B n).mem_region.mp hi)
    exact (B n).mem_region.mpr ⟨by linarith [neg_le_abs ((B n).pressure i-l)],
      by linarith [neg_le_abs ((B n).pressure i-h)]⟩
  have co (v : ℝ) := (B n).eventMass_add_compl ((B n).region (Ioi (l-d))) v
  simp_rw [compl_upper] at co
  have up : (B n).eventMass (p n) ((B n).region (Ioi (l-d))) ≤
      (B n).eventMass u ((B n).region (Ioi (l-d))) := (B n).cut_mono _ hu
  linarith [co u,co (p n)]

/-- A sharp global zero-free strip when the high phase is an endpoint and
the support below the low phase is no wider than the phase gap. -/
theorem zero_free_strip (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    (support : ∀ n i, (B n).pressure i ∈ Icc L h) (span : l-L ≤ h-l)
    {b : ℝ} (hb : 0 < b) (hb' : b < π/(h-l)) :
    ∀ᶠ n in atTop, ∀ z : ℂ, |size n * z.im| ≤ b → (B n).replica z ≠ 0 := by
  have gap := sub_pos.mpr H.lt
  have δ : 0 < π/2 - b*((h-l)/2) := by linarith [(lt_div_iff₀ gap).mp hb']
  let d := min ((h-l)/2) ((π/2-b*((h-l)/2))/b/2)
  have hd : 0 < d := lt_min (half_pos gap) (half_pos (div_pos δ hb))
  have du : d < h-l := lt_of_le_of_lt (min_le_left ..) (by linarith)
  let R := (h-l)/2+d
  have hR : b*R < π/2 := by
    have hh : d ≤ (π/2-b*((h-l)/2))/b/2 := min_le_right ..
    have sm : d*2*b ≤ π/2-b*((h-l)/2) := (le_div_iff₀ hb).mp (by linarith)
    unfold R
    linarith
  have pos : 0 < R := add_pos (half_pos gap) hd
  have cp : 0 < cos (b*R) := cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos hb pos, pi_pos],hR⟩
  filter_upwards [H.split_support ht hq hd du (half_pos cp)] with n hn z hz
  rcases hn z.re with low|high
  · refine (B n).arc_exclusion hz hR (p := (L+l)/2) _ ?_ low
    intro i hi
    have hle : (B n).pressure i ≤ l+d :=
      not_lt.mp fun he => hi ((B n).mem_region.mpr he)
    unfold R
    rw [abs_le]
    constructor <;> linarith [(support n i).1]
  · refine (B n).arc_exclusion hz hR (p := (l+h)/2) _ ?_ high
    intro i hi
    have hle : l-d < (B n).pressure i :=
      not_le.mp fun he => hi ((B n).mem_region.mpr he)
    unfold R
    rw [abs_le]
    constructor <;> linarith [(support n i).2]

end Peaks
end IsingGraphCovers.Ensemble
