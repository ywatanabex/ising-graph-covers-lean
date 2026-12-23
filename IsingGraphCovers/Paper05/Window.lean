module

public import IsingGraphCovers.Paper05.Allocation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Example 6.9: the actual power of the sample size in the rounded window. -/
public section
noncomputable section
open Filter Topology
namespace IsingGraphCovers.PaperV.Switch

theorem cubic_scale (N r : ℝ) (hN : 0 < N) :
    Real.sqrt N * (4*r/(3*N))^3 = (64/27) * (r / N^(5/6 : ℝ))^3 := by
  have e : Real.sqrt N * (N^(5/6 : ℝ))^3 = N^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN]
    norm_num
  rw [div_pow,div_pow,mul_pow,mul_pow,← e]
  field_simp
  ring

private theorem cube_test {ι : Type} {l : Filter ι} {x : ι → ℝ} :
    Tendsto (fun i => (64/27 : ℝ) * (x i)^3) l (𝓝 0) ↔ Tendsto x l (𝓝 0) := by
  constructor
  · intro ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht (64/27*ε^3) (by positivity)] with i hi
    simp only [Real.dist_eq,sub_zero,abs_mul,abs_pow,abs_of_pos (show (0:ℝ)<64/27 by norm_num)] at hi ⊢
    by_contra! h
    exact hi.not_ge (by gcongr)
  · intro ht
    simpa using (ht.pow 3).const_mul (64/27:ℝ)

/-- `t` is the continuous-allocation centre and `u` the integer one.
The RHS is precisely `r = o(N^(5/6))`. -/
theorem five_sixths {ι : Type} {l : Filter ι} {N r t u : ι → ℝ}
    (hN : ∀ᶠ i in l, 0 < N i) (hr : ∀ᶠ i in l, 0 < r i)
    (hs : Tendsto (fun i => r i / N i) l (𝓝 0)) (ht : Tendsto t l (𝓝 (1/5)))
    (he : ∀ᶠ i in l, P (4*r i/(3*N i)) fixed (5*t i) = 0)
    (hround : Tendsto (fun i => Real.sqrt (N i) * (u i - t i)) l (𝓝 0)) :
    Tendsto (fun i => Real.sqrt (N i) * (u i - (1+4*r i/(3*N i))/5)) l (𝓝 0) ↔
    Tendsto (fun i => r i / (N i)^(5/6:ℝ)) l (𝓝 0) := by
  have hs' : Tendsto (fun i => 4*r i/(3*N i)) l (𝓝 0) := by
    have h := hs.const_mul (4/3:ℝ)
    rw [mul_zero] at h
    exact h.congr (fun i => by ring)
  have hn : ∀ᶠ i in l, 4*r i/(3*N i) ≠ 0 := by
    filter_upwards [hN,hr] with i hi hi'
    positivity
  have h := window_iff hs' ht hn he hround
  simp only [add_sub_cancel] at h
  rw [h]
  exact (tendsto_congr' (hN.mono fun i hi => cubic_scale _ (r i) hi)).trans cube_test

end IsingGraphCovers.PaperV.Switch
