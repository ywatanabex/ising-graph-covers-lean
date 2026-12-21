module
public import IsingGraphCovers.Common.Ensemble

/-! The width of the replica-number window. The input is an equal-weight
two-point limit at the actual finite-size centers. No rate of convergence of
those centers, nor any large deviation principle, is assumed here. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter

variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] (A : Ensemble M Ω)

def observe (q : ℝ) (f : ℝ → ℝ) :=
  ∑ H, A.prob q H * f (A.pressure H)

theorem observe_window [Nonempty Ω] (q s : ℝ) (f : ℝ → ℝ) :
    A.observe (q + s / M) f =
      A.observe q (fun p => exp (s*p) * f p) / A.observe q (fun p => exp (s*p)) := by
  unfold observe
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro H _
  rw [A.prob_window, div_mul_eq_mul_div, mul_assoc]

/-- Test all continuous functions, as appropriate for uniformly bounded
pressures. The index n corresponds to n+1 sheets. The state space may
change with the index, in particular for conditioning on connectivity. -/
theorem two_phase_window {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    (B : ∀ n, Ensemble (n+1) (X n)) (q : ℕ → ℝ) (a b : ℝ)
    (center : ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => (B n).observe (q n) f) atTop (nhds ((f a + f b) / 2)))
    (s : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (B n).observe (q n + s / ((n+1 : ℕ) : ℝ)) f) atTop
      (nhds ((f a + exp (s*(b-a)) * f b) / (1 + exp (s*(b-a))))) := by
  have he : Continuous (fun p : ℝ => exp (s*p)) := by fun_prop
  have top := center (fun p => exp (s*p) * f p) (he.mul hf)
  have bot := center _ he
  have ht := top.div bot (by positivity)
  simp_rw [observe_window]
  have eql : ((exp (s*a) * f a + exp (s*b) * f b) / 2) /
      ((exp (s*a) + exp (s*b)) / 2) =
      (f a + exp (s*(b-a)) * f b) / (1 + exp (s*(b-a))) := by
    rw [mul_sub, exp_sub]
    field_simp
  rw [← eql]
  exact ht

end IsingGraphCovers.Ensemble
