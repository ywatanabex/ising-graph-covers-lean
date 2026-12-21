module
public import IsingGraphCovers.Paper01.BetheWarm
public import IsingGraphCovers.Paper01.BetheCold
public import IsingGraphCovers.Paper01.FieldTemperature

/-! Two-sided control over the entire interval of tilts, with an elementary
zero-field proof of the lower pressure bound in the high-temperature range. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set
open scoped Topology Classical

open Residual
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

def UniformResidual : Prop :=
  ∃ (ε δ C : ℝ), 0 < ε ∧ 0 < δ ∧ 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ q ∈ Icc (0:ℝ) ((G.cycleRank / G.excess J h pB + ε) * log m),
      0 < G.residualMoment J h pB m q ∧
      |log (G.residualMoment J h pB m q)| ≤ C * (m:ℝ)^(1-δ)

variable {G J h pB}

theorem residual_half (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hs : ∀ (m : ℕ) (w : Wiring E m), 0 ≤ G.gain J h pB w)
    {m : ℕ} (hm : 2 ≤ m) {q : ℝ} (hq : 0 ≤ q) :
    1/2 ≤ G.residualMoment J h pB m q := by
  obtain ⟨T⟩ := tree_of_rank hc hr
  rw [residual_aligned T]
  have hT : 2 ≤ Fintype.card (Chord T) := by rw [chords T hc]; exact hr
  exact (free_half hT hm).trans (mean_mono _ (fun t _ =>
    one_le_exp_iff.mpr (mul_nonneg hq (hs m (liftTuple T t)))))

theorem CutBound.two_sided (H : G.CutBound J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hs : ∀ (m : ℕ) (w : Wiring E m), 0 ≤ G.gain J h pB w) :
    G.UniformResidual J h pB := by
  obtain ⟨ε,δ,C,he,hd,hC,hu⟩ := H.uniform
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let d := min δ 1
  refine ⟨ε,d,C+log 2,he,lt_min hd one_pos,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop 2] with m up hm q hq
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hl := residual_half hc hr hs hm hq.1
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hl
  have hu' := (log_le_iff_le_exp hp).mpr (up q hq)
  have hlow := log_le_log (by norm_num) hl
  rw [one_div,log_inv] at hlow
  have b1 : (m:ℝ)^(1-δ) ≤ (m:ℝ)^(1-d) := rpow_le_rpow_of_exponent_le h1
    (by unfold d; linarith [min_le_left δ (1:ℝ)])
  have b2 : 1 ≤ (m:ℝ)^(1-d) := Real.one_le_rpow h1 (sub_nonneg.mpr (min_le_right ..))
  refine ⟨hp,abs_le.mpr ?_⟩
  constructor <;> linarith [mul_le_mul_of_nonneg_left b1 hC,
    mul_le_mul_of_nonneg_left b2 hlog.le,mul_le_mul_of_nonneg_left b2 hC]

end IsingGraphCovers.Graph

namespace IsingGraphCovers.Bethe
open Real Filter Set Circuit
open scoped Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E)

theorem high_interval (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {g : ℕ} (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.UniformResidual (fun _ => J) 0 (pressure G 0 (fun _ => J)) := by
  obtain ⟨j,hj,hw⟩ := high_temperature_with_gain G H
  exact ⟨j,hj,fun J hJ => (hw J hJ).1.two_sided hc hr (hw J hJ).2⟩

end IsingGraphCovers.Bethe
