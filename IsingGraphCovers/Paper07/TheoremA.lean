module
public import IsingGraphCovers.Paper07.Concentration

/-! Paper VII, Theorem A from the variational and local-law inputs.
The finite BP count is derived directly from Proposition 3.2. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII.Principle
open Real Filter Topology Finset BP
open scoped Classical

variable {X I E V : Type} [Fintype E] [DecidableEq E]
  {P : Principle X I} {L : ∀ n, Wiring E n → X} {u : ℕ → ℝ} {N : ℕ → ℕ}

theorem Concentrates.in_probability {f : ∀ n, Wiring E n → ℝ} {y : ℝ}
    (h : P.Concentrates L N u f y) (hN : Tendsto N atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => P.prob L (N k) (u (N k)) {w | ε ≤ |f (N k) w - y|}) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc'⟩ := h ε hε
  have hs : Tendsto speed atTop atTop := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_atTop₀
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
    ((hs.comp hN).const_mul_atTop hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with k
    exact div_nonneg (div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le)
      (by positivity)) (P.total_pos L _ _).le
  · simpa only [Function.comp_def, neg_mul] using hc'

variable [TopologicalSpace X] [CompactSpace X] {t v : ℝ}

/-- If the cost is low, no bounded component size carries a positive fraction. -/
theorem theoremA_small (est : P.Estimates L t) (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hb : P.cost t v ≤ P.baseRate) (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun k => P.free L (N k) t) atTop (𝓝 (P.U t))) (K : ℕ)
    (hc : Continuous (P.share fun d => if 0 < d ∧ d ≤ K then 1 else 0)) :
    P.Concentrates L N u
      (fun n w => P.share (fun d => if 0 < d ∧ d ≤ K then 1 else 0) (L n w)) 0 :=
  transfer est ht hN hu hf hc (fun _ hx => P.small_components ht hd hb hx K) _
    (fun _ _ _ => rfl)

/-- If the cost is high, convergence holds along the full sequence, and
only one component size survives. -/
theorem theoremA_finite (est : P.Estimates L t) (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hb : P.baseRate < P.cost t v) (hu : Tendsto u atTop (𝓝 t))
    (hc : ∀ d : ℕ, 0 < d → Continuous (P.share fun k => if k = d then 1 else 0)) :
    Tendsto (fun n => P.free L n t) atTop (𝓝 (P.U t)) ∧
    ∃ d : ℕ, 0 < d ∧ 1 / (d : ℝ) = P.cost t v - P.baseRate ∧
      P.Concentrates L id u
        (fun n w => P.share (fun k => if k = d then 1 else 0) (L n w)) 1 := by
  have hf := free_tendsto est ht hd hb
  obtain ⟨d,hp,he,_,hm⟩ := P.common_size ht hd hb
  exact ⟨hf,d,hp,he,transfer est ht tendsto_id hu hf (hc d hp) hm _ (fun _ _ _ => rfl)⟩

variable [Fintype V] [DecidableEq V] (G : Graph V E)

omit [Fintype V] [DecidableEq V] in
/-- Component concentration does not use any BP measurement. -/
theorem components (est : P.Estimates L t) (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun k => P.free L (N k) t) atTop (𝓝 (P.U t)))
    (hc : Continuous P.density)
    (he : ∀ n, 0 < n → ∀ w, (↑(G.lift w).components : ℝ) / n = P.density (L n w)) :
    P.Concentrates L N u (fun n w => (↑(G.lift w).components : ℝ) / n)
      (max (P.cost t v - P.baseRate) 0) :=
  transfer est ht hN hu hf hc (fun _ hx => P.density_eq ht hd hx) _ he

def realRate (J : E → ℝ) (h : ∀ n, V × Fin n → ℝ) (n : ℕ) (w : Wiring E n) :=
  log (Nat.card (RealRoot (G.lift w) (fun e => exp (2 * J e.1))
    (fun x => exp (2 * h n x))) : ℝ) / log 2 / n

/-- Theorem A, component and root-count conclusions. The empirical law
identifies the density, and the finite root formula is proved for every wiring. -/
theorem theoremA (est : P.Estimates L t) (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun k => P.free L (N k) t) atTop (𝓝 (P.U t)))
    (hc : Continuous P.density)
    (he : ∀ n, 0 < n → ∀ w, (↑(G.lift w).components : ℝ) / n = P.density (L n w))
    (hG : G.support.Connected) (hr : P.rank = G.cycleRank)
    {J : E → ℝ} (hJ : ∀ e, J e ≠ 0) (h : ∀ n, V × Fin n → ℝ)
    (test : ∀ n, 0 < n → radius (comparison G (fun e => |tanh (J e)|)) < 1 ∨
      ∃ B : ℝ, Strong G J B ∧ ∀ x : V × Fin n, largeField G J B x.1 (h n x)) :
    P.Concentrates L N u (fun n w => (↑(G.lift w).components : ℝ) / n)
        (max (P.cost t v - P.baseRate) 0) ∧
      P.Concentrates L N u (realRate G J h) (max P.baseRate (P.cost t v)) ∧
      ∀ n, 0 < n → ∀ w : Wiring E n, Nat.card (PositiveRoot (G.lift w)
        (fun e => exp (2 * J e.1)) (fun x => exp (2 * h n x))) = 1 := by
  refine ⟨components G est ht hd hN hu hf hc he, ?_, ?_⟩
  · apply transfer est ht hN hu hf (continuous_const.add hc)
      (fun _ hx => P.rate_eq ht hd hx)
    intro n hn w
    have : NeZero n := ⟨hn.ne'⟩
    have hr' := (proposition32 G hG w hJ (h n) (test n hn)).2
    change realRate G J h n w = P.baseRate + P.density (L n w)
    rw [baseRate, hr, ← he n hn w]
    exact hr'
  · intro n hn w
    have : NeZero n := ⟨hn.ne'⟩
    exact (proposition32 G hG w hJ (h n) (test n hn)).1.positive

end IsingGraphCovers.PaperVII.Principle
