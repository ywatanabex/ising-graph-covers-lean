module
public import IsingGraphCovers.Paper04.ConnectedSelection
public import IsingGraphCovers.Paper04.WindowSeparation
public import IsingGraphCovers.Paper04.TriangleWindow
public import IsingGraphCovers.Paper04.Influence
public import IsingGraphCovers.Paper04.ExactDynamics
public import IsingGraphCovers.Paper04.ExactZeros
public import IsingGraphCovers.Paper04.Wings
public import IsingGraphCovers.Paper04.Mixture
public import IsingGraphCovers.Paper04.Envelope

/-! The same coupling exhibits a macroscopic transition in each ensemble,
slow Metropolis rewiring at coexistence, and fast single-site spin mixing. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Filter Set Ensemble Chain Orbits
open scoped Classical Topology

def FastSpins (J : ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : Wiring (Fin 6) m) (k : ℕ),
    4 * (m:ℝ) * log (16*m) / (1-3*tanh J) ≤ k →
    let W := Heat.weight (base.lift w) J
    Stochastic (Heat.kernel W) ∧ Stationary (Heat.kernel W) (Heat.gibbs W) ∧
      (∀ s, Heat.gibbs W s = W s / base.coverZ (couplings J) 0 w) ∧
      Mixed (Heat.kernel W) (Heat.gibbs W) k

/-- The pressure center, limiting fraction and slow exponent are outputs.
There is no input about the enumeration of covers or the critical window. -/
theorem main : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
    Law J ∧
    (∀ t ≥ (0:ℝ),
      Tendsto (base.leading (couplings J) 0 (P J) t) atTop (𝓝 (max 0 (t*gain J-3))) ∧
      Tendsto (conditionalRate base (couplings J) 0 (P J) t) atTop
        (𝓝 (max 0 (t*aDia (tanh J)-2)))) ∧
    3*tanh J < 1 ∧ FastSpins J ∧
    ∃ x, Jump J x ∧
    ∃ θ ∈ Ioo (P J+gain J*x) (P J+gain J), ∃ q : ℕ → ℝ,
      Peaks.Half (covers J) θ q ∧
      (∀ n, Stochastic (moves J q n) ∧ Stationary (moves J q n) (μ J q n)) ∧
      ∃ y ∈ Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Icc x 1) y ∧
        Slow (moves J q) (μ J q) (barrier x y) := by
  obtain ⟨a,ha,macroLaw⟩ := macroscopic
  obtain ⟨b,hb,small⟩ := Circuit.small_interval (Fin 6) 3
  refine ⟨min a b,lt_min ha hb,fun J hJ => ?_⟩
  obtain ⟨H,limits⟩ := macroLaw J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  have bd := (small J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩).bethe
  norm_num at bd
  have contraction : 3*tanh J < 1 := by linarith
  obtain ⟨x,jump⟩ := H.jump
  obtain ⟨θ,l,r⟩ := exists_between jump.peaks.lt
  obtain ⟨q,hq,slow⟩ := H.rewiring jump (θ := θ) ⟨l,r⟩
  refine ⟨H,limits,contraction,?_,x,jump,θ,⟨l,r⟩,q,hq,fun n =>
    ⟨stochastic J q n,stationary_moves J q n⟩,slow⟩
  intro m _ w k hk
  exact Heat.spin_mixing w hJ.1.le contraction hk

/-- The exact all-tetrahedral median in Theorems B and D. The threshold
used for comparison is arbitrary. The first index is n = M - 1. -/
theorem exact_coexistence : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
    Endpoint J ∧ FastSpins J ∧ (∀ n : ℕ, 1 ≤ n → ∃! z, mass J n z = 1/2) ∧
    ∃ x, Jump J x ∧ ∃ q : ℕ → ℝ, Exact J q ∧
      Tendsto (fun n => q n - reference J x n) atTop (𝓝 0) ∧
      (∀ θ ∈ Ioo (P J+gain J*x) (P J+gain J), ∀ p : ℕ → ℝ, Peaks.Half (covers J) θ p →
        Tendsto (fun n => size n*(q n-p n)) atTop (𝓝 0)) ∧
      (∀ s : ℝ, Tendsto (fun n => mass J n (q n+s/size n)) atTop
        (𝓝 (1/(1+exp (-s*(gain J*(1-x))))))) ∧
      ∃ y ∈ Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Icc x 1) y ∧
        Slow (moves J q) (μ J q) (barrier x y) := by
  obtain ⟨a,ha,all⟩ := endpoint
  obtain ⟨b,hb,law⟩ := main
  refine ⟨min a b,lt_min ha hb,fun J hJ => ?_⟩
  have H := all J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  have fast := (law J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩).2.2.2.1
  obtain ⟨x,jump⟩ := H.toLaw.jump
  obtain ⟨q,hq⟩ := H.centers
  exact ⟨H,fast,fun _ hn => H.unique hn,x,jump,q,hq,H.location jump hq,
    fun _ ht _ hp => H.equivalent jump ht hp hq,H.logistic jump hq,H.rewiring jump hq⟩

/-- Actual three-edge circuits and the displacement of the exact center.
These conclusions use only the small-coupling interval. -/
theorem structural_window : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
    ∃ x, Jump J x ∧ ∃ q : ℕ → ℝ, Exact J q ∧
    (∀ z < coefficient J x, ∀ᶠ n in atTop, z < displacement J x q n) ∧
    Tendsto (fun n => size n*(q n-reference J x n)) atTop atTop ∧
    Tendsto (fun n => mass J n (reference J x n)) atTop (𝓝 0) ∧
    ∀ (u : ℕ → ℝ) (s : ℝ), Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s) →
      ∀ f : (ℝ × ℝ) × ℝ → ℝ, Continuous f →
      Tendsto (fun n => ∑ w, (covers J n).prob (u n) w * f (pair J n w,density n w))
        atTop (𝓝 ((1-profile J x s)*f ((x,x),4*x) + profile J x s*f ((1,1),4))) := by
  obtain ⟨j,hj,ep⟩ := endpoint
  refine ⟨j,hj,fun J hJ => ?_⟩
  have H := ep J hJ
  have ht : 0 < tanh J := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith [hJ.1])))
      (by norm_num)) (cosh_pos _)
  obtain ⟨x,jump⟩ := H.toLaw.jump
  obtain ⟨q,hq⟩ := H.centers
  exact ⟨x,jump,q,hq,fun _ h => H.correction_lower jump ht hq h,
    H.shift_exceeds_window jump ht hq,H.unshifted jump ht hq,
    fun _ _ hu _ hf => H.triangle_window ht jump hq hu hf⟩

end IsingGraphCovers.Tetrahedron
