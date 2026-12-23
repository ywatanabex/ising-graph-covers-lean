module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Section 5: deterministic root comparison on the good event.
The real functions are the old and new normalized polynomials in the
coordinate `y = N (t - t̄)`. The hypotheses hold only on the segment
between the already localized roots, not on the whole real line. -/
public section
open Set Finset
namespace IsingGraphCovers.PaperVI

/-- At the fold `d'(0)=0`, `p(0)=0`. The derivative of the path
product is expressed through its logarithmic derivative `-G p'(0)`. -/
theorem fold_coefficient {b d p A B : ℂ → ℂ} {G L : ℂ}
    (hl : L ≠ 0) (hb : 2+b 0 ≠ 0) (hd : HasDerivAt d 0 0)
    (hp : HasDerivAt p L 0) (hp0 : p 0 = 0) (hd0 : d 0 = 0)
    (ha : DifferentiableAt ℂ A 0) (hB : DifferentiableAt ℂ B 0)
    (hw : HasDerivAt b (-G*L*b 0) 0)
    (he : (fun x => 2*b x/(2+b x)) =ᶠ[nhds 0] fun x => A (d x) + B (d x)*p x) :
    B 0 = -4*G*b 0/(2+b 0)^2 := by
  have h₁ := (hw.const_mul 2).div (hw.const_add 2) hb
  have h₂ := (((show DifferentiableAt ℂ A (d 0) by rwa [hd0]).hasDerivAt.comp 0 hd).add
    (((show DifferentiableAt ℂ B (d 0) by rwa [hd0]).hasDerivAt.comp 0 hd).mul hp))
  have h := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  simp only [Function.comp_apply,hd0,hp0,mul_zero,zero_add] at h
  apply mul_right_cancel₀ hl
  rw [← h]
  ring

private theorem secant_point {f : ℝ → ℝ} {x y : ℝ}
    (hd : ∀ z ∈ uIcc x y, DifferentiableAt ℝ f z) :
    ∃ z ∈ uIcc x y, |z-x| ≤ |y-x| ∧ deriv f z * (y-x) = f y - f x := by
  have hc : ContinuousOn f (uIcc x y) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have h' : DifferentiableOn ℝ f (uIcc x y) := fun z hz => (hd z hz).differentiableWithinAt
  rcases lt_trichotomy x y with h | h | h
  · rw [uIcc_of_le h.le] at hc h' ⊢
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f h hc (h'.mono Ioo_subset_Icc_self)
    refine ⟨z,Ioo_subset_Icc_self hz,?_,(eq_div_iff (sub_ne_zero.mpr h.ne')).mp e⟩
    rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
    linarith [hz.2]
  · subst y; exact ⟨x, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge h.le] at hc h' ⊢
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f h hc (h'.mono Ioo_subset_Icc_self)
    refine ⟨z,Ioo_subset_Icc_self hz,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
      linarith [hz.1]
    · linear_combination -((eq_div_iff (sub_ne_zero.mpr h.ne')).mp e)

/-- `g` is the old function, `f` the new one. At the old zero the
two-configuration residual is `f - A*f/2 - B*(f'+g')/2`.
All fixed constants in the small one-step bounds are absorbed in `b,r`.
Only `b²` and `r` have to be summed over steps. -/
theorem root_step {f g : ℝ → ℝ} {x y A B C b r : ℝ}
    (hx : g x = 0) (hy : f y = 0)
    (hd : ∀ z ∈ uIcc x y, DifferentiableAt ℝ f z) (hC : 0 < C)
    (hmin : ∀ z ∈ uIcc x y, 1 ≤ C * |deriv f z|)
    (hlip : ∀ z ∈ uIcc x y, |deriv f z - deriv f x| ≤ C * |z-x|)
    (ha : |A| ≤ b) (hb : |B| ≤ b) (hsmall : b ≤ 1)
    (hval : |f x - g x| ≤ b+r) (hder : |deriv f x - deriv g x| ≤ b+r)
    (hr : |f x - g x - (A*((f x + g x)/2) + B*((deriv f x + deriv g x)/2))| ≤ r) :
    |y-x+B| ≤ C * (C^2+2) * (b^2+r) := by
  obtain ⟨z,hz,hzx,he⟩ := secant_point hd
  rw [hx,sub_zero] at hval
  rw [hx,sub_zero,add_zero] at hr
  rw [hy,zero_sub] at he
  have b0 := (abs_nonneg _).trans hb
  have r0 := (abs_nonneg _).trans hr
  have step : |y-x| ≤ C*(b+r) := by
    calc
      _ ≤ C * |deriv f z| * |y-x| := le_mul_of_one_le_left (abs_nonneg _) (hmin z hz)
      _ = C*|f x| := by rw [mul_assoc,← abs_mul,he,abs_neg]
      _ ≤ _ := by gcongr
  have err : |deriv f z - (deriv f x + deriv g x)/2| ≤ (C^2+1/2)*(b+r) := by
    rw [show deriv f z - (deriv f x + deriv g x)/2 =
      (deriv f z-deriv f x)+(deriv f x-deriv g x)/2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [hlip z hz, mul_le_mul_of_nonneg_left (hzx.trans step) hC.le]
  have bound : |deriv f z * (y-x+B)| ≤ (C^2+2)*(b^2+r) := by
    let R := f x - (A*(f x/2)+B*((deriv f x+deriv g x)/2))
    rw [show deriv f z * (y-x+B) =
      (deriv f z-(deriv f x+deriv g x)/2)*B - A*(f x/2) - R by
        unfold R; linear_combination he]
    apply (abs_sub _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (C^2+1/2)*(b+r)*b + b*((b+r)/2) + r := by
        have hR : |R| ≤ r := hr
        gcongr
      _ ≤ _ := by
        have hbr : b*r ≤ r := mul_le_of_le_one_left r0 hsmall
        nlinarith [mul_le_mul_of_nonneg_left hbr (sq_nonneg C),sq_nonneg b]
  calc
    _ ≤ C * |deriv f z| * |y-x+B| := le_mul_of_one_le_left (abs_nonneg _) (hmin z hz)
    _ ≤ _ := by rw [mul_assoc,← abs_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left bound hC.le

theorem many_steps (k : ℕ) (y B b r : ℕ → ℝ) (K : ℝ)
    (h : ∀ i < k, |y (i+1)-y i+B i| ≤ K * (b i ^ 2 + r i)) :
    |y k - y 0 + ∑ i ∈ range k, B i| ≤ K * ∑ i ∈ range k, (b i ^ 2 + r i) := by
  rw [← sum_range_sub y,← sum_add_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i (mem_range.mp hi))

open MeasureTheory in
/-- Finite-size Markov step, before taking the probability tolerance
to zero. There is no independence assumption on successive errors. -/
theorem good_event_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (good : Set Ω) (E : Ω → ℝ) (e : ℕ → Ω → ℝ)
    (k : ℕ) {A q K : ℝ} (hA : 0 < A) (hq : 0 < q)
    (hb : ∀ ω ∈ good, |E ω| ≤ ∑ i ∈ range k, e i ω)
    (hn : ∀ i < k, ∀ ω, 0 ≤ e i ω)
    (hi : ∀ i < k, Integrable (e i) μ)
    (hm : ∑ i ∈ range k, ∫ ω, e i ω ∂μ ≤ K*q) :
    μ.real {ω | A*q < |E ω|} ≤ μ.real goodᶜ + K/A := by
  let S := fun ω => ∑ i ∈ range k, e i ω
  have h₁ : Integrable S μ :=
    integrable_finsetSum _ (fun i h => hi i (mem_range.mp h))
  have h₂ : 0 ≤ᵐ[μ] S := Filter.Eventually.of_forall fun ω =>
    sum_nonneg fun i h => hn i (mem_range.mp h) ω
  have hs : (∫ ω, S ω ∂μ) ≤ K*q := by
    unfold S
    rw [integral_finsetSum _ (fun i h => hi i (mem_range.mp h))]
    exact hm
  have he := (mul_meas_ge_le_integral_of_nonneg h₂ h₁ (A*q)).trans hs
  have hu : {ω | A*q < |E ω|} ⊆ goodᶜ ∪ {ω | A*q ≤ S ω} := by
    intro ω h
    by_cases hg : ω ∈ good
    · exact Or.inr (le_trans (le_of_lt h) (hb ω hg))
    · exact Or.inl hg
  apply ((measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)).trans
  apply add_le_add le_rfl
  rw [le_div_iff₀ hA]
  apply le_of_mul_le_mul_right _ hq
  linarith

end IsingGraphCovers.PaperVI
