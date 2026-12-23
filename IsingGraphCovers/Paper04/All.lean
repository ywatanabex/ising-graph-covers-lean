module
public import IsingGraphCovers.Paper04.Stars
public import IsingGraphCovers.Paper01.LocalZeros

/-! Macroscopic law, two-scale count and pressure window for all covers.
The center here splits the pressure at an interior cut. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Orbits Circuit Ensemble Filter Set
open scoped Topology

abbrev couplings (J : ℝ) : Fin 6 → ℝ := fun _ => J
abbrev P (J : ℝ) := Bethe.pressure base 0 (couplings J)
abbrev gain (J : ℝ) := aK4 (tanh J)
abbrev covers (J : ℝ) (n : ℕ) := base.allCovers (couplings J) 0 (n+1)
abbrev X (J : ℝ) := base.normalized (couplings J) 0 (P J)

structure Law (J : ℝ) : Prop where
  pressure : P J = 4*log 2 + 6*log (cosh J)
  cost : base.excess (couplings J) 0 (P J) = gain J
  leading : ∀ t ≥ (0:ℝ), Tendsto (base.leading (couplings J) 0 (P J) t)
    atTop (𝓝 (max 0 (t*gain J - 3)))
  speeds : base.TwoSpeeds (couplings J) 0 (P J)
  count : Count (covers J) 3 (gain J) (P J) (X J)
  residual : base.UniformResidual (couplings J) 0 (P J)

/-- All inputs, including the Bethe maximum and the residual estimate,
are consequences of small positive coupling. -/
theorem all_covers : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, Law J := by
  obtain ⟨s,hs,hsmall⟩ := small_interval (Fin 6) 3
  obtain ⟨b,hb,hw⟩ := Bethe.high_temperature_with_gain base balance.lift
  refine ⟨min s b,lt_min hs hb,fun J hJ => ?_⟩
  have h := hsmall J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  obtain ⟨cut,nn⟩ := hw J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩
  have hr : 2 ≤ base.cycleRank := by rw [rank]; decide
  have W := cut.wiringLaw conn hr nn
  have L : LeadingLaw base (couplings J) 0 (P J) :=
    leading_warm conn hr h.pos.le h.half (fun _ => h.pos) (fun _ => le_rfl)
      (by simpa [couplings] using h.bethe)
  have D := two_lines conn hr cut.residual W L
  have C := W.toCount
  unfold TwoLines at D
  dsimp only [P,couplings] at D
  rw [rank,excess h,Nat.cast_ofNat] at D C
  refine ⟨?_,excess h,fun t ht => (D.2.2 t ht).1,
    cut.residual.twoSpeeds conn hr W.pos W.support,C,cut.two_sided conn hr nn⟩
  unfold P couplings
  rw [Bethe.tree_eq _ h.pos.le h.bethe, treePressure]
  norm_num

variable {J : ℝ}

/-- Critical pressure for any converging offset in the window. -/
theorem Law.variational (H : Law J) {v : ℕ → ℝ} {y : ℝ} (hv : Tendsto v atTop (𝓝 y)) :
    ∃ z ∈ Icc (0:ℝ) 1, (∀ x ∈ Icc (0:ℝ) 1, Rate.rate 3 (gain J*y) x ≤ Rate.rate 3 (gain J*y) z) ∧
      Tendsto (fun n => (covers J n).centered (P J) (3/gain J * log (size n) + v n) / size n)
        atTop (𝓝 (Rate.rate 3 (gain J*y) z)) := by
  obtain ⟨z,hz,best,_⟩ := H.count.moving_offset hv
  exact ⟨z,hz,best,H.count.critical_moment hv hz best⟩

def reference (J x : ℝ) (n : ℕ) :=
  3/gain J*log (size n) + log (x*(1-x)^2)/gain J

structure Jump (J x : ℝ) : Prop where
  small : x ∈ Ioo (0:ℝ) (1/3)
  equation : log x = 3*(x-1)
  peaks : Peaks (covers J) (reference J x) (P J+gain J*x) (P J+gain J)
  nearest : (∀ᶠ n in atTop, (covers J n).heights.Nonempty) ∧
    Tendsto (fun n => size n * sInf (covers J n).heights) atTop (𝓝 (π/(gain J*(1-x))))

theorem Law.jump (H : Law J) : ∃ x, Jump J x := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := Phase.coexistence_root (by norm_num : (1:ℝ)<3)
  refine ⟨x,hx,he,?_,H.count.nearest (by norm_num) hx he⟩
  have pos : 0 < 1-x := by linarith [hx.2]
  have eq : tilt 3 (gain J) (Count.critical 3 x) = reference J x := by
    funext n
    rw [tilt,Count.critical,reference,log_mul hx.1.ne' (pow_pos pos 2).ne',log_pow]
    push_cast
    ring
  rw [← eq]
  exact H.count.peaks (by norm_num) hx he

variable {x : ℝ}

theorem Jump.window (H : Jump J x) :
    CoexistenceWindow (covers J) (reference J x) (P J+gain J*x) (P J+gain J) :=
  H.peaks.window_law

/-- Genuine finite zeros, simple and locally unique around each lattice point. -/
theorem Jump.local_zeros (H : Jump J x) {θ : ℝ}
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) {q : ℕ → ℝ}
    (hq : Peaks.Half (covers J) θ q) (k : ℤ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in atTop,
      (∃! w, w ∈ Metric.closedBall (Peaks.lattice (P J+gain J*x) (P J+gain J) k) r ∧
        (covers J n).replica (q n + w / (size n : ℂ)) = 0) ∧
      ∀ w ∈ Metric.closedBall (Peaks.lattice (P J+gain J*x) (P J+gain J) k) r,
        deriv (covers J n).replica (q n + w / (size n : ℂ)) ≠ 0 :=
  H.peaks.local_zero ht hq k

end IsingGraphCovers.Tetrahedron
