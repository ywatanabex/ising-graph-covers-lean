module
public import IsingGraphCovers.Paper04.TriangleGain
public import IsingGraphCovers.Paper04.Wings

/-! The triangle density follows the tetrahedral fraction throughout the finite window. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Set
variable {J x s : ℝ} {q u : ℕ → ℝ}

def density (n : ℕ) (w : Wiring E (n+1)) := (triangleCount w:ℝ) / size n

theorem Law.triangle_gap (H : Law J) (ht : 0 < tanh J) (n : ℕ) (w : Wiring E (n+1)) :
    0 ≤ density n w - 4 * base.sheetFraction n w ∧
    density n w - 4 * base.sheetFraction n w ≤
      (4*gain J/aTri (tanh J)) * |X J n w - base.sheetFraction n w| := by
  obtain ⟨lo,hi⟩ := H.triangle_bounds ht w
  have a := size_pos n
  have b := H.count.ha
  have c := aTri_pos ht
  rw [density,Graph.sheetFraction,← mul_div_assoc,← sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr (by exact_mod_cast lo)) a.le,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [← mul_div_right_comm,le_div_iff₀ c,div_mul_eq_mul_div,div_le_iff₀ a,
    mul_assoc,sub_mul (X J n w),div_mul_cancel₀ _ a.ne']
  have r : gain J * (X J n w * size n) = base.gain (couplings J) 0 (P J) w := by
    rw [X,Graph.normalized,H.cost,← mul_assoc,mul_div_cancel₀ _ b.ne',
      sub_mul,div_mul_cancel₀ _ a.ne',Graph.gain]
    unfold size
    ring
  linarith

private theorem approximate (H : Law J) (ht : 0 < tanh J)
    {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, ∀ n (w : Wiring E (n+1)),
      |f (pair J n w,density n w) - f (pair J n w,4*(pair J n w).2)| ≤
        ε + K * |(pair J n w).1 - (pair J n w).2| := by
  let D := 4*gain J/aTri (tanh J)
  have dp : 0 < D := div_pos (mul_pos (by norm_num) H.count.ha) (aTri_pos ht)
  let S := square ×ˢ Icc (0:ℝ) (4+D)
  have cp : IsCompact S := square_compact.prod isCompact_Icc
  obtain ⟨C,hC⟩ := cp.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨δ,hd,un⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous hf.continuousOn) ε he
  let B := 2*|C|/δ
  have bp : 0 ≤ B := by unfold B; positivity
  refine ⟨B*D,fun n w => ?_⟩
  let p := pair J n w
  have h : p ∈ square := H.in_square n w
  obtain ⟨lo,hi⟩ := H.triangle_gap ht n w
  change 0 ≤ density n w-4*p.2 at lo
  change density n w - 4*p.2 ≤ D * |p.1-p.2| at hi
  have d : |p.1-p.2| ≤ 1 := abs_le.mpr
    ⟨by linarith [h.1.1,h.2.2],by linarith [h.1.2,h.2.1]⟩
  have a : (p,density n w) ∈ S := ⟨h,by
    change density n w ∈ Icc (0:ℝ) (4+D)
    exact ⟨by linarith [h.2.1],by linarith [h.2.2,mul_le_of_le_one_right dp.le d]⟩⟩
  have b : (p,4*p.2) ∈ S := ⟨h,⟨by change 0 ≤ 4*p.2; linarith [h.2.1],
    by change 4*p.2 ≤ 4+D; linarith [h.2.2]⟩⟩
  by_cases small : density n w - 4*p.2 < δ
  · have r := un _ a _ b (by simp [Prod.dist_eq,Real.dist_eq,abs_of_nonneg lo,hd,small])
    rw [Real.dist_eq] at r
    exact r.le.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg bp dp.le) (abs_nonneg _)))
  have lo' := mul_le_mul_of_nonneg_left ((le_of_not_gt small).trans hi) bp
  rw [show B*δ = 2*|C| from div_mul_cancel₀ _ hd.ne',← mul_assoc] at lo'
  apply (abs_sub ..).trans
  have c₁ : |f (p,density n w)| ≤ C := hC _ a
  have c₂ : |f (p,4*p.2)| ≤ C := hC _ b
  change |f (p,density n w)| + |f (p,4*p.2)| ≤ ε + B*D*|p.1-p.2|
  linarith [le_abs_self C]

theorem Endpoint.triangle_window (H : Endpoint J) (ht : 0 < tanh J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s))
    {f : (ℝ × ℝ) × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∑ w, (covers J n).prob (u n) w * f (pair J n w,density n w))
      atTop (𝓝 ((1-profile J x s)*f ((x,x),4*x) + profile J x s*f ((1,1),4))) := by
  let g := fun p : ℝ × ℝ => f (p,4*p.2)
  let diff := fun p : ℝ × ℝ => |p.1-p.2|
  have a := H.joint_window jump hq hu (f := g) (by unfold g; fun_prop)
  have b := H.joint_window jump hq hu (f := diff) (by unfold diff; fun_prop)
  simp only [diff,sub_self,abs_zero,mul_zero,add_zero] at b
  simp only [g,mul_one] at a
  have close : Tendsto (fun n => (∑ w, (covers J n).prob (u n) w*f (pair J n w,density n w)) -
      mean J g n (u n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨K,hK⟩ := approximate H.toLaw ht hf (half_pos he)
    have small := (b.const_mul K).eventually_lt_const (show K*0 < ε/2 by simpa using half_pos he)
    filter_upwards [small] with n hn
    let A := covers J n
    rw [Real.dist_eq,sub_zero,mean,← Finset.sum_sub_distrib]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..)
    have bd (w) :
        |A.prob (u n) w*f (pair J n w,density n w) - A.prob (u n) w*g (pair J n w)| ≤
          A.prob (u n) w*(ε/2) + K*(A.prob (u n) w*diff (pair J n w)) := by
      rw [← mul_sub,abs_mul,abs_of_pos (A.prob_pos ..),mul_left_comm K,← mul_add]
      exact mul_le_mul_of_nonneg_left (hK n w) (A.prob_pos ..).le
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun w _ => bd w))
    rw [Finset.sum_add_distrib,← Finset.sum_mul,A.sum_prob,one_mul,← Finset.mul_sum]
    change ε/2 + K*mean J diff n (u n) < ε
    linarith
  simpa only [g,sub_add_cancel,zero_add] using close.add a

end IsingGraphCovers.Tetrahedron
