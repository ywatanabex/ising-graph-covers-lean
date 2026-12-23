module
public import IsingGraphCovers.Paper01.Localization
public import IsingGraphCovers.Paper04.AxisDistance
public import IsingGraphCovers.Paper04.WindowSeparation

/-! The entire low strip is localized at the exact all-tetrahedral
median. The constant-order approximation misses it on the window scale. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology ENNReal
variable {J x : ℝ} {q : ℕ → ℝ}

theorem Jump.axis_limit (j : Jump J x) :
    Tendsto (fun n => ENNReal.ofReal (size n) * (covers J n).axisDistance)
      atTop (𝓝 (ENNReal.ofReal (π/(gain J*(1-x))))) :=
  axisDistance_limit j.nearest.1 j.nearest.2

/-- The bound is uniform in the real part of the replica order. -/
theorem Endpoint.localization (H : Endpoint J) (j : Jump J x) (hq : Exact J q)
    {A : ℝ} (hA : 0 < A) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, (covers J n).replica z = 0 →
      size n * |z.im| ≤ A → size n * |z.re - q n| ≤ C := by
  obtain ⟨θ,hθ,hu⟩ := exists_between (show x < 1 by linarith [j.small.2])
  have ha := H.count.ha
  have ht : P J+gain J*θ ∈ Ioo (P J+gain J*x) (P J+gain J) :=
    ⟨by linarith [mul_lt_mul_of_pos_left hθ ha],by linarith [mul_lt_of_lt_one_right ha hu]⟩
  obtain ⟨p,hp⟩ := j.peaks.centers ht
  have cut : ∀ᶠ n in atTop, (covers J n).eventMass (p n) (Count.cut (X J) θ n) = 1/2 := by
    simp_rw [H.count.cut_eq]
    exact hp
  obtain ⟨C,hC,loc⟩ := H.count.localization (by norm_num) j.small j.equation ⟨hθ,hu⟩ cut hA
  have shift := (H.equivalent j ht hp hq).abs
  rw [abs_zero] at shift
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [loc,shift.eventually_lt_const one_pos] with n hn hs z hz hb
  rw [abs_mul,abs_of_pos (size_pos n)] at hs
  have bound := mul_le_mul_of_nonneg_left (abs_sub_le z.re (p n) (q n)) (size_pos n).le
  rw [abs_sub_comm (p n),mul_add] at bound
  exact bound.trans (add_le_add (hn z hz hb) hs.le)

/-- The uncorrected center lies outside every fixed rescaled disc
about a zero, even though it differs from the median by o(1). -/
theorem Endpoint.reference_free (H : Endpoint J) (j : Jump J x) (ht : 0 < tanh J)
    (hq : Exact J q) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ z : ℂ, size n * ‖z - reference J x n‖ ≤ A →
      (covers J n).replica z ≠ 0 := by
  obtain ⟨C,_,loc⟩ := H.localization j hq hA
  filter_upwards [loc,(H.shift_exceeds_window j ht hq).eventually
    (eventually_gt_atTop (A+C))] with n hn big z hz zero
  have m := (size_pos n).le
  have im := (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (z - reference J x n)) m).trans hz
  have re := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z - reference J x n)) m).trans hz
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at im
  rw [Complex.sub_re,Complex.ofReal_re] at re
  have c := hn z zero im
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (z.re - reference J x n)) m,
    mul_le_mul_of_nonneg_left (neg_le_abs (z.re - q n)) m]

end IsingGraphCovers.Tetrahedron
