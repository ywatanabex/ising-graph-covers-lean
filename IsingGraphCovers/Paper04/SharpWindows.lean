module
public import IsingGraphCovers.Paper04.InteriorUpper

/-! The correction for all covers and the connected window on a common interval. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

/-- The hypotheses on the two residual averages are consequences of the
coupling range. The first index is n = M - 1. -/
theorem residual_bounds : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    Endpoint J ∧ 0 < tanh J ∧ Diamond.CompletionBound J ∧
    ∀ x : ℝ, x < 1 → InteriorExpansion J x := by
  obtain ⟨a,ha,on⟩ := endpoint
  obtain ⟨b,hb,light⟩ := Inventory.interval
  refine ⟨min a b,lt_min ha hb,fun J hj => ?_⟩
  have H := on J ⟨hj.1,hj.2.trans (min_le_left ..)⟩
  have h := light J ⟨hj.1,hj.2.trans (min_le_right ..)⟩
  exact ⟨H,h.small.pos,Diamond.completion_bound H.toLaw h.small,
    fun _ hx => (h.interior H.toLaw hx).expansion H.toLaw h.small.pos hx⟩

/-- First correction at the actual probability median and pressure and
density limits for the connected ensemble, with no counting hypotheses. -/
theorem sharp_windows : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    (∃ x ∈ Set.Ioo (0:ℝ) (1/3), log x = 3*(x-1) ∧
      ∃ q : ℕ → ℝ, Exact J q ∧
        Tendsto (fun n => size n*(q n-reference J x n)/size n^power J)
          atTop (𝓝 (4*exp (aTri (tanh J)*offset J x)/(gain J*(1-x))))) ∧
    (∀ (v : ℕ → ℝ) (y : ℝ), Tendsto v atTop (𝓝 y) →
      Tendsto (fun n => (Diamond.model J n).centered (P J) (Diamond.order J n (v n))/size n)
        atTop (𝓝 (maximum (Diamond.value J*y))) ∧
      ∀ ε > (0:ℝ), Tendsto (fun n => (Diamond.model J n).eventMass (Diamond.order J n (v n))
        (Diamond.deviation J (response (Diamond.value J*y)) ε n)) atTop (𝓝 0)) ∧
    ∀ x ∈ Set.Ioo (0:ℝ) 1, ∃ y : ℝ, ∀ ε > (0:ℝ),
      Tendsto (fun n => (Diamond.model J n).eventMass (Diamond.order J n y)
        (Diamond.deviation J x ε n)) atTop (𝓝 0) := by
  obtain ⟨j,hj,bounds⟩ := residual_bounds
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨H,ht,b,f⟩ := bounds J hJ
  obtain ⟨x,hx⟩ := H.toLaw.jump
  obtain ⟨q,hq⟩ := H.centers
  have B := b.localBounds
  exact ⟨⟨x,hx.small,hx.equation,q,hq,H.first_correction hx ht hq (f x (by linarith [hx.small.2]))⟩,
    fun _ _ hv => ⟨Diamond.variational H.toLaw ht B hv,
      fun _ he => Diamond.concentration H.toLaw ht B hv he⟩,
    fun _ hy => Diamond.selectable H.toLaw ht B hy⟩

end IsingGraphCovers.Tetrahedron
