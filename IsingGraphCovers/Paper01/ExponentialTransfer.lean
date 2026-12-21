module
public import IsingGraphCovers.Paper01.PressureLDP

/-! Transferring the pressure LDP across a superexponentially small error
on the same finite probability spaces, including the boundary of [0,1]. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set Ensemble
open scoped Topology Classical

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  (B : ∀ n, Ensemble (n+1) (X n)) (q : ℕ → ℝ) (u v : ∀ n, X n → ℝ)

def EquivalentAtSize : Prop :=
  ∀ δ > (0:ℝ), ∀ K : ℝ, ∀ᶠ n in atTop,
    (B n).eventMass (q n) (Finset.univ.filter fun i => δ ≤ |u n i - v n i|) ≤
      exp (size n * -K)

variable {B q u v}

private theorem split_cost (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, exp (size n * (b-ε)) + exp (size n * (b-ε)) ≤ exp (size n * b) := by
  filter_upwards [(size_atTop.atTop_mul_const he).eventually (eventually_ge_atTop (log 2))]
    with n hn
  change log 2 ≤ size n * ε at hn
  rw [← two_mul,← Real.exp_log (by norm_num : (0:ℝ)<2),← exp_add,exp_le_exp]
  linarith

private theorem split_mass {n : ℕ} (A : Ensemble (n+1) (X n)) (t : ℝ)
    (S U W : Finset (X n)) (sub : ∀ i ∈ S, i ∈ U ∨ i ∈ W) :
    A.eventMass t S ≤ A.eventMass t U + A.eventMass t W := by
  unfold eventMass
  rw [← Finset.sum_union_inter]
  apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun i _ => (A.prob_pos ..).le)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_union.mpr (sub i hi))
    (fun i _ _ => (A.prob_pos ..).le)

theorem PressureLDP.transfer {I : ℝ → ℝ} (H : PressureLDP B u q size I)
    (hc : ContinuousOn I (Icc (0:ℝ) 1)) (hs : ∀ n i, v n i ∈ Icc (0:ℝ) 1)
    (heq : EquivalentAtSize B q u v) : PressureLDP B v q size I := by
  refine ⟨hs,size_atTop,?_,?_⟩
  · intro S b hb ε he
    obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/4) (by positivity)
    let P := {x : ℝ | ∃ y ∈ S, y ∈ Icc (0:ℝ) 1 ∧ |x-y| < δ}
    have hp : ∀ x ∈ P, x ∈ Icc (0:ℝ) 1 → b-ε/4 ≤ I x := by
      rintro x ⟨y,hy,h',d⟩ hx
      have := hδ x hx y h' (by rwa [Real.dist_eq])
      rw [Real.dist_eq,abs_lt] at this
      linarith [hb _ hy h']
    filter_upwards [H.upper P _ hp (ε/4) (by positivity),heq δ hd (b-ε/2),
      split_cost (-b+ε) (half_pos he)] with n up bad cost T ht
    let U := Finset.univ.filter (fun i => u n i ∈ P)
    have good := up U (fun _ h => (Finset.mem_filter.mp h).2)
    rw [show -(b-ε/4)+ε/4 = -b+ε-ε/2 by ring] at good
    rw [show -(b-ε/2) = -b+ε-ε/2 by ring] at bad
    refine le_trans (split_mass _ _ _ _ _ ?_) ((add_le_add good bad).trans cost)
    intro i hi
    rcases lt_or_ge |u n i-v n i| δ with h|h
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v n i,ht _ hi,hs n i,h⟩)
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  intro S ho x hx hx' ε he
  obtain ⟨d,hd,sub⟩ := Metric.isOpen_iff.mp ho _ hx
  let P := Metric.ball x (d/2)
  filter_upwards [H.lower P Metric.isOpen_ball x (Metric.mem_ball_self (half_pos hd)) hx'
    _ (half_pos he),heq _ (half_pos hd) (I x+ε),
    split_cost (-I x-ε/2) (half_pos he)] with n lo bad cost T ht
  let U := Finset.univ.filter (fun i => u n i ∈ P)
  have low := lo U (fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [show -I x-ε/2-ε/2 = -I x-ε by ring] at cost
  rw [show -(I x+ε) = -I x-ε by ring] at bad
  refine le_of_add_le_add_right ((cost.trans low).trans (le_trans
    (split_mass _ _ _ T _ ?_) (add_le_add le_rfl bad)))
  intro i hi
  by_cases h : d/2 ≤ |u n i-v n i|
  · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hd' : dist (u n i) x < d/2 := (Finset.mem_filter.mp hi).2
  apply Or.inl
  apply ht i
  apply sub
  rw [Metric.mem_ball]
  have hd'' := dist_triangle (v n i) (u n i) x
  rw [dist_comm (v n i) (u n i),Real.dist_eq (u n i) (v n i)] at hd''
  linarith

end IsingGraphCovers.Ensemble
