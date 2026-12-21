module
public import IsingGraphCovers.Paper01.CriticalMoment
public import IsingGraphCovers.Paper01.SheetTilt

/-! Part I A(b). The superexponential comparison holds uniformly along
every convergent offset sequence in the critical window. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set Ensemble
open scoped Topology Classical

open Faces Residual
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

/-- Quantitative discrepancy bound in Proposition A(b). -/
theorem ResidualEstimate.sheetTail (R : G.ResidualEstimate J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < G.excess J h pB)
    (hs : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1)
    {v : ℕ → ℝ} {y : ℝ} (hv : Tendsto v atTop (𝓝 y)) :
    ∀ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n in atTop,
      (G.allCovers J h (n+1)).eventMass (G.cycleRank/G.excess J h pB * log (size n) + v n)
        (Finset.univ.filter fun w => δ ≤ |G.normalized J h pB n w - G.sheetFraction n w|) ≤
          exp (size n * -(c * log (size n))) := by
  intro δ hd
  obtain ⟨T,H⟩ := rescale R hc hr ha
  have hs' := units_mem J h T pB hs
  obtain ⟨θ,ht,hu⟩ := Residual.uniform H hs'
  have ht' := chords T hc
  rw [ht'] at ht
  have hp : 0 < (G.cycleRank : ℝ) := by exact_mod_cast (show 0 < G.cycleRank by omega)
  have hr' : 2 ≤ Fintype.card (Chord T) := ht'.symm ▸ hr
  let r : ℝ := G.cycleRank
  let a := G.excess J h pB
  have hθ : 0 < (θ-r)/2 := half_pos (sub_pos.mpr ht)
  refine ⟨(θ-r)/2 * δ, mul_pos hθ hd, ?_⟩
  have L := tendsto_log_atTop.comp size_atTop
  filter_upwards [free_tail hr' hu hs' hd, L.eventually (eventually_ge_atTop 0),
    (L.const_mul_atTop hp).eventually (eventually_ge_atTop (1-y*a)),
    (L.const_mul_atTop hθ).eventually (eventually_ge_atTop (2/δ + (y*a+1))),
    (hv.mul_const a).eventually (Ioo_mem_nhds (show y*a-1 < y*a by linarith)
      (show y*a < y*a+1 by linarith))] with n tail hlog lo hi hv'
  have e : (r/a * log (size n) + v n)*a = r*log (size n)+v n*a := by
    have : 0 < a := ha
    field_simp
  change 0 ≤ log (size n) at hlog
  change 1-y*a ≤ r * log (size n) at lo
  change 2/δ + (y*a+1) ≤ (θ-r)/2 * log (size n) at hi
  have gap : 2 ≤ ((θ-r)/2 * log (size n) - v n*a) * δ :=
    (div_le_iff₀ hd).mp (by linarith [hv'.2])
  apply sheet_tilt T ha
  intro m hm
  apply tail _ (mul_nonneg (mul_pos hθ hd).le hlog) _ hm
  · change 0 ≤ (r/a * log (size n) + v n)*a
    linarith [hv'.1]
  · change _ ≤ (θ * log (size n) - (r/a * log (size n) + v n)*a)*δ
    rw [e]
    linarith

theorem ResidualEstimate.sheetEquivalent (R : G.ResidualEstimate J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < G.excess J h pB)
    (hs : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1)
    {v : ℕ → ℝ} {y : ℝ} (hv : Tendsto v atTop (𝓝 y)) :
    EquivalentAtSize (fun n => G.allCovers J h (n+1))
      (fun n => G.cycleRank/G.excess J h pB * log (size n) + v n)
      (G.normalized J h pB) G.sheetFraction := by
  intro δ hd K
  obtain ⟨c,hc',tail⟩ := R.sheetTail hc hr ha hs hv δ hd
  filter_upwards [tail, ((tendsto_log_atTop.comp size_atTop).const_mul_atTop hc').eventually
    (eventually_ge_atTop K)] with n hn hk
  exact hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hk) (size_pos n).le))

/-- Both speeds in A(b). The two observables have exactly the same rate
function at speed M, with no uniqueness assumption on its minimizers. -/
def TwoSpeeds (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Prop :=
  let B := fun n => G.allCovers J h (n+1)
  let u := G.normalized J h pB
  let a := G.excess J h pB
  let r : ℝ := G.cycleRank
  PressureLDP B u (fun _ => 0) (fun n => size n * log (size n)) (fun x => r*x) ∧
  ∀ (v : ℕ → ℝ) (y : ℝ), Tendsto v atTop (𝓝 y) →
    let q := fun n => r/a * log (size n) + v n
    let g := Rate.rate r (a*y)
    ∃ z ∈ Icc (0:ℝ) 1, (∀ x ∈ Icc (0:ℝ) 1, g x ≤ g z) ∧
      Tendsto (fun n => (B n).centered pB (q n) / size n) atTop (𝓝 (g z)) ∧
      (∀ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ n in atTop,
        (B n).eventMass (q n) (Finset.univ.filter fun w => δ ≤ |u n w - G.sheetFraction n w|) ≤
          exp (size n * -(c * log (size n)))) ∧
      PressureLDP B u q size (fun x => g z - g x) ∧
      PressureLDP B G.sheetFraction q size (fun x => g z - g x)

theorem ResidualEstimate.twoSpeeds (R : G.ResidualEstimate J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < G.excess J h pB)
    (hs : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1) : G.TwoSpeeds J h pB := by
  have H := (R.wiringLaw hc hr ha hs).toCount
  obtain ⟨T⟩ := tree_of_rank hc hr
  refine ⟨H.untilted,fun v y hv => ?_⟩
  obtain ⟨z,hz,best,L⟩ := H.moving_offset hv
  exact ⟨z,hz,best,H.critical_moment hv hz best,R.sheetTail hc hr ha hs hv,
    L,L.transfer (continuous_const.sub (Count.continuous_rate ..)).continuousOn
    (fraction_mem T) (R.sheetEquivalent hc hr ha hs hv)⟩

end IsingGraphCovers.Graph

namespace IsingGraphCovers.Circuit
open Set
theorem TreeBalance.twoSpeeds {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} (H : TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.TwoSpeeds (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) := by
  obtain ⟨j,hj,h⟩ := Bethe.high_temperature_with_gain G H.lift
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨cut,nn⟩ := h J hJ
  exact cut.residual.twoSpeeds hc hr cut.pos (cut.wiringLaw hc hr nn).support
end IsingGraphCovers.Circuit
