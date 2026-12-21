module

public import IsingGraphCovers.Common.Ising

/-! Canonical ensemble with uniform base measure on a finite state type.
Use all wirings or the subtype of connected wirings, retaining the labels. -/
@[expose] public noncomputable section
namespace IsingGraphCovers

structure Ensemble (M : ℕ) (Ω : Type) where
  Z : Ω → ℝ
  pos : ∀ H, 0 < Z H

namespace Graph
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V]
variable (G : Graph V E) (J : E → ℝ) (h : V → ℝ)

def allCovers (M : ℕ) : Ensemble M (Wiring E M) :=
  ⟨G.coverZ J h, G.coverZ_pos J h⟩

def connectedCovers (M : ℕ) : Ensemble M (G.ConnectedWiring M) :=
  ⟨fun w => G.coverZ J h w.val, fun w => G.coverZ_pos J h w.val⟩

end Graph

namespace Ensemble
open Real
variable {M : ℕ} {Ω : Type} (A : Ensemble M Ω)

def pressure [NeZero M] (H : Ω) := log (A.Z H) / M
def weight (q : ℝ) (H : Ω) := exp (q * log (A.Z H))

theorem weight_rpow (q : ℝ) (H : Ω) : A.weight q H = (A.Z H) ^ q := by
  rw [Real.rpow_def_of_pos (A.pos H), mul_comm]
  rfl

variable [Fintype Ω]

def total (q : ℝ) := ∑ H, A.weight q H
def moment (q : ℝ) := A.total q / (Fintype.card Ω : ℝ)
def prob (q : ℝ) (H : Ω) := A.weight q H / A.total q

/-- Analytic continuation of the moment in the replica number q.
These zeros differ from zeros in the activity of an individual cover. -/
def replica (q : ℂ) :=
  (∑ H, Complex.exp (q * (log (A.Z H) : ℂ))) / (Fintype.card Ω : ℂ)

theorem replica_real (q : ℝ) : A.replica q = (A.moment q : ℂ) := by
  simp [replica, moment, total, weight, Complex.ofReal_exp]

def centered (pB q : ℝ) := log (A.moment q) - q * M * pB

def scaled (_hM : 1 < M) (pB t : ℝ) :=
  A.centered pB (t * log M) / (M * log M)

theorem prob_zero (H : Ω) : A.prob 0 H = 1 / (Fintype.card Ω : ℝ) := by
  simp [prob, weight, total]

variable [Nonempty Ω]

theorem total_pos (q : ℝ) : 0 < A.total q :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem sum_prob (q : ℝ) : ∑ H, A.prob q H = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (A.total_pos q).ne'

theorem prob_pos (q : ℝ) (H : Ω) : 0 < A.prob q H :=
  div_pos (exp_pos _) (A.total_pos q)

omit [Nonempty Ω] [Fintype Ω] in
theorem weight_window [NeZero M] (q s : ℝ) (H : Ω) :
    A.weight (q + s / M) H = A.weight q H * exp (s * A.pressure H) := by
  unfold weight pressure
  rw [← Real.exp_add]
  congr 1
  ring

/-- Exact change of law at scale 1/M, prior to taking any phase limit. -/
theorem prob_window [NeZero M] (q s : ℝ) (H : Ω) :
    A.prob (q + s / M) H =
      A.prob q H * exp (s * A.pressure H) /
        ∑ K, A.prob q K * exp (s * A.pressure K) := by
  have h (K : Ω) : A.prob q K * exp (s * A.pressure K) =
      A.weight (q + s / M) K / A.total q := by
    rw [A.weight_window, prob, div_mul_eq_mul_div]
  simp_rw [h]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (A.total_pos q).ne']
  rfl

end Ensemble
end IsingGraphCovers
