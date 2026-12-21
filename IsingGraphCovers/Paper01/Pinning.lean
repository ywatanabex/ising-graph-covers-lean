module
public import IsingGraphCovers.Paper01.ClusterCost

/-! The cost of the pinned event from a finite cluster expansion. This step
uses only that each cluster prefers the reference spin with probability ≥ 1/2. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Polymer

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def pinned (G : Graph V E) (J : E → ℝ) (h : ℝ) (F : Finset V) :=
  ∑ s : Spin V with ∀ v ∈ F, s v = decide (0 ≤ h), term G J h s

def Clusters.pin (A : Clusters V) (h : ℝ) :=
  ∑ X ∈ A.outcome, A.p X * ∏ C ∈ X, (1 + exp (-2 * C.card * |h|))⁻¹

theorem Clusters.reference (A : Clusters V) (h : ℝ) :
    exp (-A.average) ≤ A.pin h := by
  apply A.jensen.trans
  refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_left ?_ (A.nn _ hX)
  rw [show -(X.card:ℝ) = ∑ _ ∈ X, (-1:ℝ) by simp,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro C _
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  have h1 := exp_le_one_iff.mpr (show -2 * (C.card:ℝ) * |h| ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (by simp) (abs_nonneg _))
  linarith [add_one_le_exp 1]

/-- K and L can be chosen before the lift or the coupling vector. -/
theorem pin_constants (D : ℕ) {γ u : ℝ} (hg : 0 < γ) (hu : 0 < u) :
    ∃ (K : ℕ) (L : ℝ), 0 ≤ L ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] (A : Clusters W)
      (R : ℕ) (c h : ℝ), A.Data D K R γ c L →
      exp (-(u*A.pins.card + Fintype.card W * exp (-c*R))) ≤ A.pin h := by
  let y := min (1/2:ℝ) (u/4)
  have yp : 0 < y := lt_min (by norm_num) (by positivity)
  have yd : y ≤ 1/2 := min_le_left _ _
  have yu : y ≤ u/4 := min_le_right _ _
  let x := y/(2:ℝ)^D
  have xp : 0 < x := by unfold x; positivity
  have eq : (2:ℝ)^D*x = y := mul_div_cancel₀ _ (by positivity)
  have x1 : x ≤ 1 := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := D)
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (1/((u/2)*γ))
  rw [div_lt_iff₀ (by positivity)] at hK
  have hk : 1 ≤ u/2*(γ*K) := by linarith
  refine ⟨K,(K+1/γ)*(-log x),mul_nonneg (by positivity)
    (neg_nonneg.mpr (log_nonpos xp.le x1)),?_⟩
  intro W _ _ A R c h H
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (A.reference h)
  apply (H.bound (half_pos hu) hg hk xp x1 le_rfl (eq.le.trans yd)).trans
  rw [eq]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl

end IsingGraphCovers.Cold
