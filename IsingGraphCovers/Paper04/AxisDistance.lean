module
public import IsingGraphCovers.Paper01.Height
public import IsingGraphCovers.Paper04.PressureGrid

/-! Distance from the replica zero set to the whole real axis.
The infimum of the empty set is infinity, even at finite size. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Set Filter
open scoped Topology ENNReal

variable {M : ℕ} {Ω : Type} [Fintype Ω]

def axisDistance (A : Ensemble M Ω) : ℝ≥0∞ := sInf (ENNReal.ofReal '' A.heights)

theorem axisDistance_of_nonempty {A : Ensemble M Ω} (hne : A.heights.Nonempty) :
    A.axisDistance = ENNReal.ofReal (sInf A.heights) := by
  let _ : Nonempty A.heights := hne.to_subtype
  rw [axisDistance,sInf_image',sInf_eq_iInf' A.heights,ENNReal.ofReal_iInf]

theorem axisDistance_of_empty {A : Ensemble M Ω} (h : A.heights = ∅) :
    A.axisDistance = ⊤ := by simp [axisDistance,h]

variable {X : ℕ → Type} [∀ n, Fintype (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)}

theorem axisDistance_limit {d : ℝ} (hne : ∀ᶠ n in atTop, (B n).heights.Nonempty)
    (lim : Tendsto (fun n => size n * sInf (B n).heights) atTop (𝓝 d)) :
    Tendsto (fun n => ENNReal.ofReal (size n) * (B n).axisDistance)
      atTop (𝓝 (ENNReal.ofReal d)) := by
  refine (ENNReal.tendsto_ofReal lim).congr' ?_
  filter_upwards [hne] with n hn
  rw [axisDistance_of_nonempty hn,ENNReal.ofReal_mul (size_pos n).le]

theorem axisDistance_escape (free : ∀ A > (0:ℝ), ∀ᶠ n in atTop, ∀ z : ℂ,
    size n * |z.im| ≤ A → (B n).replica z ≠ 0) :
    Tendsto (fun n => ENNReal.ofReal (size n) * (B n).axisDistance) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro k
  have hp : (0:ℝ) < k+1 := by positivity
  filter_upwards [free (k+1) hp] with n hn
  have le : ENNReal.ofReal ((k+1)/size n) ≤ (B n).axisDistance := by
    apply le_sInf
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀' (size_pos n)]
    exact (lt_of_not_ge (fun h => hn z h hz)).le
  have h := mul_le_mul_of_nonneg_left le (bot_le : 0 ≤ ENNReal.ofReal (size n))
  rw [← ENNReal.ofReal_mul (size_pos n).le,mul_div_cancel₀ _ (size_pos n).ne'] at h
  exact lt_of_lt_of_le ((ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.natCast_ne_top k)).mpr
    (by rw [ENNReal.toReal_natCast]; linarith)) h

theorem SelectableInterval.escape [∀ n, Nonempty (X n)] {a b : ℝ}
    (H : SelectableInterval B a b) :
    Tendsto (fun n => ENNReal.ofReal (size n) * (B n).axisDistance) atTop (𝓝 ⊤) :=
  axisDistance_escape fun _ => H.strip

end IsingGraphCovers.Ensemble
