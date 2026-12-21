module
public import IsingGraphCovers.Paper01.MomentRange

/-! The upper rate in the manuscript, without a connected limit hypothesis. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical


def Flat (f : ℕ → ℝ) : Prop := ∀ ε > (0:ℝ), ∀ᶠ n in atTop, f n ≤ ε

theorem low_limit : Tendsto (fun n : ℕ => -(1:ℝ)/n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem flat_limit {f : ℕ → ℝ} (lo : ∀ᶠ n in atTop, -(1:ℝ)/n ≤ f n) :
    Flat f ↔ Tendsto f atTop (𝓝 0) := by
  refine ⟨fun h => tendsto_order.mpr ⟨?_,?_⟩,fun h ε he =>
    (h.eventually_lt_const he).mono fun _ x => x.le⟩
  · intro x hx
    filter_upwards [lo,low_limit.eventually_const_lt hx] with n a b using b.trans_le a
  intro x hx
  filter_upwards [h _ (half_pos hx)] with n a using a.trans_lt (half_lt_self hx)

theorem flat_iff {f : ℕ → ℝ} {C : ℝ} (lo : ∀ᶠ n in atTop, -(1:ℝ)/n ≤ f n)
    (up : ∀ᶠ n in atTop, f n ≤ C) : limsup f atTop = 0 ↔ Flat f := by
  refine ⟨fun h ε he => ?_,fun h => ((flat_limit lo).mp h).limsup_eq⟩
  by_contra h'
  have fr : ∃ᶠ n in atTop, ε ≤ f n :=
    (not_eventually.mp h').mono fun n hn => (lt_of_not_ge hn).le
  exact he.not_ge ((le_limsup_of_frequently_le fr (isBoundedUnder_of_eventually_le up)).trans_eq h)

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

def sigma (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) :=
  sSup {t | 0 ≤ t ∧ limsup (connectedRate G J h pB t) atTop = 0}

def tau (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) :=
  sSup {t | 0 ≤ t ∧ limsup (G.leading J h pB t) atTop = 0}

variable (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB)
include hc hr H

theorem connected_flat {t : ℝ} (ht : 0 ≤ t) :
    limsup (connectedRate G J h pB t) atTop = 0 ↔ Flat (connectedRate G J h pB t) := by
  apply flat_iff (C := t * cap G J h pB)
  · filter_upwards [eventually_gt_atTop 1] with m hm using (range_bound hc hr H ht hm).1
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact (range_bound hc hr H ht hm).2.1.trans (range_bound hc hr H ht hm).2.2

theorem leading_limit {t : ℝ} (ht : 0 ≤ t) :
    limsup (G.leading J h pB t) atTop = 0 ↔ Tendsto (G.leading J h pB t) atTop (𝓝 0) := by
  have lo : ∀ᶠ m in atTop, -(1:ℝ)/m ≤ G.leading J h pB t m := by
    filter_upwards [eventually_gt_atTop 1] with m hm
    exact (range_bound hc hr H ht hm).1.trans (range_bound hc hr H ht hm).2.1
  exact (flat_iff (C := t * cap G J h pB) lo ((eventually_gt_atTop 1).mono
    fun _ hm => (range_bound hc hr H ht hm).2.2)).trans (flat_limit lo)

theorem mono_flat {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s)
    (h' : Flat (connectedRate G J h pB s)) : Flat (connectedRate G J h pB t) := by
  intro ε he
  filter_upwards [h' ε he,eventually_gt_atTop 1] with m hε hm
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have h0 : 0 < (m:ℝ) := by linarith
  have lg := (log_pos hp).le
  apply le_trans _ hε
  apply div_le_div_of_nonneg_right _ (mul_nonneg h0.le lg)
  apply log_le_log (lt_of_lt_of_le (one_div_pos.mpr h0)
    (indicator_lower hc hr H (by omega) (mul_nonneg ht lg)))
  refine mean_mono _ fun w _ => ?_
  split
  next hconn => exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs lg) (sub_nonneg.mpr (H m w hconn).le))
  exact le_rfl

end IsingGraphCovers.Orbits
