module
public import IsingGraphCovers.Paper01.OneSheet
public import IsingGraphCovers.Paper01.LocalCount

/-! Paper I, (R) implies Theorem A(a) under the pressure bounds for finite covers. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

open Faces
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (J : E → ℝ) (h : V → ℝ) (pB : ℝ) (T : RootedTree G)

/-- Probability of a window in the full labelled model, decomposed by the
number of common fixed points after tree alignment. -/
theorem wiring_decomposition (ha : 0 < G.excess J h pB) (n : ℕ) (x : ℝ) :
    G.wiringFraction J h pB n x = total (units J h T pB) n x := by
  let f := fun z : ℝ =>
    if |(log z / size n - pB) / G.excess J h pB - x| ≤ width n then (1:ℝ) else 0
  have eq : G.wiringFraction J h pB n x =
      mean Finset.univ (fun w : Wiring E (n+1) => f (G.coverZ J h w)) := by
    simp only [Graph.wiringFraction,Count.band, Graph.normalized, mean,f, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul,mul_one,denom]
    congr 2
  rw [eq,align_mean J h T]
  let g := fun (l : ℕ) (w : Wiring (Chord T) (n+1-l)) =>
    if |l / size n + units J h T pB (n+1-l) w / size n - x| ≤ width n then (1:ℝ) else 0
  refine decompose _ g ?_
  intro S w
  have hc : S.card ≤ n+1 := by simpa using S.card_le_univ
  change (if |G.normalized J h pB n (liftTuple T (extend (complement S) w)) - x|
    ≤ width n then (1:ℝ) else 0) = _
  rw [← units_ratio, units_extend J h T pB ha _ _ (Nat.add_sub_of_le hc),add_div]

end IsingGraphCovers.Residual

namespace IsingGraphCovers.Graph
open Real Set Filter Ensemble Residual Faces
open scoped Topology Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

/-- The paper's (R) on the original probability space. -/
def ResidualEstimate : Prop :=
  ∃ (ε δ C : ℝ), 0 < ε ∧ 0 < δ ∧
    ∀ᶠ m : ℕ in atTop, log (G.residualMoment J h pB m
      ((G.cycleRank / G.excess J h pB + ε) * log m)) ≤ C * (m:ℝ)^(1-δ)

variable {G J h pB}

theorem rescale (R : G.ResidualEstimate J h pB) (hc : G.support.Connected)
    (hr : 2 ≤ G.cycleRank) (ha : 0 < G.excess J h pB) :
    ∃ T : RootedTree G, Estimate (units J h T pB) := by
  obtain ⟨T⟩ := tree_of_rank hc hr
  obtain ⟨ε,δ,C,he,hd,H⟩ := R
  let a := G.excess J h pB
  refine ⟨T, G.cycleRank + a*ε, δ, max C 1, ?_, hd,
    lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
  · rw [chords T hc]
    exact lt_add_of_pos_right _ (mul_pos ha he)
  filter_upwards [H] with m hm
  have eq : Residual.moment (units J h T pB) m ((G.cycleRank + a*ε) * log m) =
      G.residualMoment J h pB m ((G.cycleRank / a + ε) * log m) := by
    rw [residual_aligned T]
    unfold Residual.moment
    congr 1
    funext w
    unfold units a
    congr 1
    field_simp
  rw [eq]
  exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

/-- Theorem A(a). The input is (R), connectivity, rank at least two,
a positive gap and the pressure bounds. No local count is assumed. -/
theorem ResidualEstimate.wiringLaw (R : G.ResidualEstimate J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < G.excess J h pB)
    (hs : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1) :
    G.WiringLaw J h pB := by
  obtain ⟨T,H⟩ := rescale R hc hr ha
  have ht := chords T hc
  refine ⟨ha,hs,fun ε he => ?_⟩
  have hr' : 2 ≤ Fintype.card (Chord T) := ht.symm ▸ hr
  filter_upwards [local_count hr' H (units_mem J h T pB hs) he] with n hb x hx
  rw [wiring_decomposition J h pB T ha]
  have h' := hb x hx
  rw [ht] at h'
  exact h'

/-- End-to-end application to the closest finite replica zeros. -/
theorem ResidualEstimate.nearest (R : G.ResidualEstimate J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < G.excess J h pB)
    (hs : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Ioo (0:ℝ) (1/G.cycleRank), log x = G.cycleRank * (x-1) ∧
      (∀ᶠ n in atTop, (G.allCovers J h (n+1)).heights.Nonempty) ∧
      Tendsto (fun n => size n * sInf (G.allCovers J h (n+1)).heights)
        atTop (𝓝 (π / ((log (G.Z J h)-pB)*(1-x)))) :=
  (R.wiringLaw hc hr ha hs).nearest hr

end IsingGraphCovers.Graph
