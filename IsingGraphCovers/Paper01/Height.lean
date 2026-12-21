module
public import IsingGraphCovers.Paper01.Strip

/-! Theorem A(e): the global limiting height of the nearest replica zeros.
No hypothesis about existence of zeros at finite size is needed. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Metric Real
open scoped Topology

def heights {M : ℕ} {Ω : Type} [Fintype Ω] (A : Ensemble M Ω) : Set ℝ :=
  {t | ∃ z : ℂ, A.replica z = 0 ∧ |z.im| = t}

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {B : ∀ n, Ensemble (n+1) (X n)} {l h θ L : ℝ} {q c : ℕ → ℝ}

namespace Peaks

theorem zero_below (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {b : ℝ} (hb : π/(h-l) < b) :
    ∀ᶠ n in atTop, ∃ z : ℂ, (B n).replica z = 0 ∧ size n * |z.im| < b := by
  have hp := sub_pos.mpr H.lt
  have hi : |(lattice l h 0).im| = π/(h-l) := by
    simp only [lattice,Int.cast_zero,mul_zero,zero_add,one_mul,Complex.div_ofReal_im]
    simp [abs_of_pos (div_pos pi_pos hp)]
  obtain ⟨ρ,hρ,he⟩ := H.local_zero ht hq 0
  let r := min ρ ((b-π/(h-l))/2)
  have hr : r ∈ Ioc 0 ρ := ⟨lt_min hρ (half_pos (sub_pos.mpr hb)),min_le_left ..⟩
  filter_upwards [he r hr] with n hn
  obtain ⟨w,hw,hz⟩ := hn.1.exists
  refine ⟨_,hz,?_⟩
  have hn' := size_pos n
  have eq : ((q n : ℂ) + w / (size n : ℂ)).im = w.im / size n := by simp
  rw [eq,abs_div,abs_of_pos hn', mul_div_cancel₀ _ hn'.ne']
  have hu := Complex.abs_im_le_norm (w-lattice l h 0)
  rw [← dist_eq_norm] at hu
  have us : |w.im-(lattice l h 0).im| ≤ r := hu.trans (mem_closedBall.mp hw)
  have bound := abs_add_le (w.im-(lattice l h 0).im) (lattice l h 0).im
  rw [sub_add_cancel, hi] at bound
  linarith [show r ≤ (b-π/(h-l))/2 from min_le_right ..]

theorem nearest (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    (support : ∀ n i, (B n).pressure i ∈ Icc L h) (span : l-L ≤ h-l) :
    (∀ᶠ n in atTop, (B n).heights.Nonempty) ∧
      Tendsto (fun n => size n * sInf (B n).heights) atTop (𝓝 (π/(h-l))) := by
  have hp := div_pos pi_pos (sub_pos.mpr H.lt)
  have ne : ∀ᶠ n in atTop, (B n).heights.Nonempty := by
    filter_upwards [H.zero_below ht hq (show π/(h-l) < π/(h-l)+1 by linarith)] with n hn
    obtain ⟨z,hz,_⟩ := hn
    exact ⟨_,z,hz,rfl⟩
  refine ⟨ne,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨b',hlo,hhi⟩ := exists_between (max_lt hb hp)
    filter_upwards [ne,H.zero_free_strip ht hq support span ((le_max_right ..).trans_lt hlo) hhi]
      with n hn hu
    apply lt_of_lt_of_le ((le_max_left ..).trans_lt hlo)
    rw [← div_le_iff₀' (size_pos n)]
    apply le_csInf hn
    rintro v ⟨z,hz,rfl⟩
    rw [div_le_iff₀' (size_pos n)]
    have hgt : b' < |size n * z.im| := lt_of_not_ge (fun hle => hu z hle hz)
    rw [abs_mul,abs_of_pos (size_pos n)] at hgt
    exact hgt.le
  · intro b hb
    filter_upwards [H.zero_below ht hq hb] with n hn
    obtain ⟨z,hz,hb'⟩ := hn
    have bd : BddBelow (B n).heights := by
      refine ⟨0,?_⟩
      rintro v ⟨w,_,rfl⟩
      exact abs_nonneg _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (csInf_le bd (show |z.im| ∈ (B n).heights from ⟨z,hz,rfl⟩)) (size_pos n).le) hb'

end Peaks

/-- Theorem A(e), global distance to the real axis, under the count in A(a).
The inequality r ≥ 2 controls the width of the remaining low-pressure side. -/
theorem Count.nearest {r a pB x : ℝ} {u : ∀ n, X n → ℝ}
    (H : Count B r a pB u) (hr : 2 ≤ r) (hx : x ∈ Ioo 0 (1/r))
    (root : log x = r * (x-1)) :
    (∀ᶠ n in atTop, (B n).heights.Nonempty) ∧
      Tendsto (fun n => size n * sInf (B n).heights) atTop (𝓝 (π/(a*(1-x)))) := by
  have peaks := H.peaks (by linarith) hx root
  obtain ⟨t,ht,ht'⟩ := exists_between peaks.lt
  obtain ⟨q,hq⟩ := peaks.centers (θ := t) ⟨ht,ht'⟩
  have ha := H.ha
  have supp (n : ℕ) (i : X n) : (B n).pressure i ∈ Icc pB (pB+a) := by
    rw [H.pressure]
    exact ⟨le_add_of_nonneg_right (mul_nonneg ha.le (H.unit n i).1),
      add_le_add le_rfl (mul_le_of_le_one_right ha.le (H.unit n i).2)⟩
  have hx' : x < 1/2 := hx.2.trans_le (one_div_le_one_div_of_le (by norm_num) hr)
  rw [show a*(1-x) = pB+a-(pB+a*x) by ring]
  exact peaks.nearest ⟨ht,ht'⟩ hq supp (by nlinarith)

end IsingGraphCovers.Ensemble
