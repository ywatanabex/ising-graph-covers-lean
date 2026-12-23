module
public import IsingGraphCovers.Paper04.CompletionMean

/-! Comparison with a fixed prescription and a two-sided untilted count. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Residual Faces
variable {m n : ℕ} {d : E → ℕ} {J : ℝ}

theorem normalizer (n : ℕ) :
    ((n+1).factorial:ℝ)^6 / Fintype.card (Ω n) ≤ size n := by
  let _inst := Surfaces.connected_states conn rank_ge n
  have h := indicator_aligned (tree 0) (couplings 0) 0 0 (m := n+1) 0
  simp only [indicatorMoment,Residual.mean,zero_mul,exp_zero,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,denom,chords _ conn,rank,Fintype.card_fin] at h
  have hc : (Fintype.card (Ω n):ℝ) / ((n+1).factorial:ℝ)^6 =
      (↑(transitive Three (n+1)).card:ℝ) / ((n+1).factorial:ℝ)^3 := by
    rw [Fintype.card_subtype]
    exact h
  rw [div_le_iff₀ (by positivity)]
  suffices h : 1 ≤ size n * ((Fintype.card (Ω n):ℝ) / ((n+1).factorial:ℝ)^6) by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
    exact h
  rw [hc,
    ← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm,size]
  have cv := connected_count third (Nat.succ_pos n)
  have ce : Fintype.card Three = 3 := (chords (tree 0) conn).trans rank
  rw [ce] at cv
  exact_mod_cast cv

def canonical {m : ℕ} (hd : count d ≤ m) : Placement m d := fun _ =>
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index d) ≤ Fintype.card (Fin m) by rw [index_card,Fintype.card_fin]; exact hd))

theorem ratio_le (J q : ℝ) (hn : 1 ≤ n) (hd : count d ≤ n+1) :
    ratio J n q d ≤ size n * completionMean J q (canonical hd) := by
  rw [ratio_identity J q n hn hd (canonical hd)]
  exact mul_le_mul_of_nonneg_right (normalizer n)
    (div_nonneg (sum_nonneg (fun _ _ => (exp_pos _).le)) (by positivity))

theorem untilted_upper (J : ℝ) (hn : 1 ≤ n) (hd : count d ≤ n+1) :
    ratio J n 0 d ≤ size n :=
  (ratio_le J 0 hn hd).trans (mul_le_of_le_one_right (size_pos n).le (completion_zero _ J))

theorem untilted_sandwich (J : ℝ) (hd : count d + 2 ≤ n+1) :
    ((n+1-count d:ℕ):ℝ)^3 / size n^6 ≤ ratio J n 0 d ∧ ratio J n 0 d ≤ size n :=
  ⟨ratio_floor J n d hd,untilted_upper J (by omega) (by omega)⟩

/-- Sufficient for the tilted bound. Only the unused pairs are random.
The indicator in the numerator enforces connectivity and rules out extra diamonds. -/
def CompletionBound (J : ℝ) : Prop :=
  ∃ θ > 2/value J, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ d : E → ℕ, ∀ hd : count d ≤ n+1,
    completionMean J (θ*log (size n)) (canonical hd) ≤ exp (size n*ε)

theorem CompletionBound.upper (u : CompletionBound J) :
    ∃ θ > 2/value J, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ d ∈ grid n,
      ratio J n (θ*log (size n)) d ≤ exp (size n*ε) := by
  obtain ⟨θ,hθ,up⟩ := u
  refine ⟨θ,hθ,fun ε he => ?_⟩
  have half : 0 < ε/2 := by positivity
  filter_upwards [up (ε/2) half,grid_cost half,eventually_ge_atTop 1] with n hu hn h d hd
  have hd' := in_grid.mp hd
  apply (ratio_le J _ h hd').trans
  refine (mul_le_mul_of_nonneg_left (hu d hd') (size_pos n).le).trans ?_
  apply (mul_le_mul_of_nonneg_right (show size n ≤ exp (size n*(ε/2)) by linarith)
    (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end IsingGraphCovers.Tetrahedron.Diamond
