module
public import IsingGraphCovers.Paper04.CompletionBound

/-! Connected critical pressure from one upper estimate on the tilted residual mass. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

variable {J y : ℝ} {v : ℕ → ℝ}

/-- The upper bound is tested at a single order strictly above the window.
The untilted lower estimate follows from the finite insertion count. -/
structure LocalBounds (J : ℝ) : Prop where
  upper : ∃ θ > 2/value J, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ d ∈ grid n,
    ratio J n (θ*log (size n)) d ≤ exp (size n*ε)

theorem CompletionBound.localBounds (h : CompletionBound J) : LocalBounds J := ⟨h.upper⟩

theorem window_remainder (H : Law J) (ht : 0 < tanh J) (bound : LocalBounds J)
    (hv : Tendsto v atTop (𝓝 y)) :
    Remainder (fun n => ratio J n (order J n (v n))) := by
  obtain ⟨θ,hθ,up⟩ := bound.upper
  have ha : 0 < 2/value J := div_pos (by norm_num) (aDia_pos ht)
  have lg := tendsto_log_atTop.comp size_atTop
  refine ⟨fun _ _ => ratio_nonneg ..,fun ε he => ?_,fun x hx ε he => ?_⟩
  · filter_upwards [up ε he,eventually_ge_atTop 1,hv.eventually_lt_const (lt_add_one y),
      lg.eventually (eventually_ge_atTop ((y+1)/(θ-2/value J)))] with n hn h1 h2 h3 d hd
    apply le_trans _ (hn d hd)
    apply ratio_mono H ht h1
    change (y+1)/(θ-2/value J) ≤ log (size n) at h3
    unfold order
    linarith [(div_le_iff₀ (sub_pos.mpr hθ)).mp h3]
  filter_upwards [local_lower J x hx ε he,eventually_ge_atTop 1,
    hv.eventually_const_lt (sub_one_lt y),
    lg.eventually (eventually_ge_atTop ((1-y)/(2/value J)))] with n hn h1 h2 h3
  apply hn.trans
  apply ratio_mono H ht h1
  change (1-y)/(2/value J) ≤ log (size n) at h3
  unfold order
  linarith [(div_le_iff₀ ha).mp h3]

/-- The free energy uses the genuine Ising spin sum, with the connected
probability normalization. Only the tilted upper bound is an input to the counting step. -/
theorem variational (H : Law J) (ht : 0 < tanh J) (bound : LocalBounds J)
    (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => (model J n).centered (P J) (order J n (v n)) / size n)
      atTop (𝓝 (maximum (value J*y))) := by
  refine (limit (window_remainder H ht bound hv) (hv.const_mul (value J))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [decomposition (aDia_pos ht : 0 < value J) hn]
  rfl

end IsingGraphCovers.Tetrahedron.Diamond
