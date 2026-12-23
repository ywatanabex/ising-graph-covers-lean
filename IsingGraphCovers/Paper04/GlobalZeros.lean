module
public import IsingGraphCovers.Paper04.MedianStrip
public import IsingGraphCovers.Paper04.ConnectedStrip

/-! Theorems B and C. Global distances to the real axis and localization
in every strip of bounded rescaled height at the same coupling. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology ENNReal

theorem Diamond.real_discs {J A : ℝ} (H : Law J) (h : Circuit.Small E 3 J) (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ p : ℝ, ∀ z ∈ Metric.closedBall (p : ℂ) (A / size n),
      (Diamond.model J n).replica z ≠ 0 := by
  filter_upwards [Diamond.zero_free H h hA] with n hn p z hz
  apply hn
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have b := (Complex.abs_im_le_norm (z - p)).trans hz
  rwa [Complex.sub_im,Complex.ofReal_im,sub_zero,le_div_iff₀' (size_pos n)] at b

/-- The infimum runs over all real parts. The two limits and the strip
statements start from small positive coupling alone. -/
theorem global_zeros : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
    ∃ x ∈ Ioo (0:ℝ) (1/3), log x = 3*(x-1) ∧
    ∃ q : ℕ → ℝ, Exact J q ∧
      (∀ᶠ n in atTop, (covers J n).heights.Nonempty) ∧
      Tendsto (fun n => ENNReal.ofReal (size n) * (covers J n).axisDistance)
        atTop (𝓝 (ENNReal.ofReal (π/(gain J*(1-x))))) ∧
      Tendsto (fun n => ENNReal.ofReal (size n) * (Diamond.model J n).axisDistance)
        atTop (𝓝 ⊤) ∧
      ∀ A > (0:ℝ),
        (∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ, (covers J n).replica z = 0 →
          size n * |z.im| ≤ A → size n * |z.re - q n| ≤ C) ∧
        (∀ᶠ n in atTop, ∀ z : ℂ, size n * ‖z - reference J x n‖ ≤ A →
          (covers J n).replica z ≠ 0) ∧
        (∀ᶠ n in atTop, ∀ z : ℂ, size n * |z.im| ≤ A →
          (Diamond.model J n).replica z ≠ 0) := by
  obtain ⟨a,ha,on⟩ := endpoint
  obtain ⟨b,hb,sm⟩ := Circuit.small_interval E 3
  refine ⟨min a b,lt_min ha hb,fun J hJ => ?_⟩
  have H := on J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  have h := sm J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩
  obtain ⟨x,hx⟩ := H.toLaw.jump
  obtain ⟨q,hq⟩ := H.centers
  exact ⟨x,hx.small,hx.equation,q,hq,hx.nearest.1,hx.axis_limit,Diamond.nearest H.toLaw h,
    fun _ hA => ⟨H.localization hx hq hA,H.reference_free hx h.pos hq hA,
      Diamond.zero_free H.toLaw h hA⟩⟩

end IsingGraphCovers.Tetrahedron
