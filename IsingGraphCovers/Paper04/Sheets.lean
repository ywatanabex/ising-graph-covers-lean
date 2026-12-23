module
public import IsingGraphCovers.Paper04.All

/-! Joint convergence of the normalized excess pressure and the fraction
of sheets in tetrahedra in the pressure-centered critical window. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology
variable {J x θ : ℝ} {q : ℕ → ℝ}

def pair (J : ℝ) (n : ℕ) (w : Wiring (Fin 6) (n+1)) : ℝ × ℝ :=
  (X J n w,base.sheetFraction n w)

def mean (J : ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) (q : ℝ) :=
  ∑ w, (covers J n).prob q w * f (pair J n w)

def square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

theorem Law.in_square (H : Law J) (n : ℕ) (w : Wiring (Fin 6) (n+1)) :
    pair J n w ∈ square :=
  ⟨H.count.unit n w,Graph.fraction_mem (tree 0) n w⟩

theorem Law.diagonal (H : Law J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hq : Peaks.Half (covers J) θ q)
    (s : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (covers J n).eventMass (q n + s / size n)
      (Finset.univ.filter fun w => δ ≤ |X J n w - base.sheetFraction n w|)) atTop (𝓝 0) := by
  let a := log (x*(1-x)^2)/gain J
  let v := fun n => (q n - reference J x n) + s / size n + a
  have hv : Tendsto v atTop (𝓝 a) := by
    simpa using (((jump.peaks.location ht hq).add
      ((tendsto_const_nhds (x := s)).div_atTop size_atTop)).add_const a)
  obtain ⟨_,_,_,_,df,_⟩ := H.speeds.2 v a hv
  obtain ⟨c,hc,tail⟩ := df δ hd
  rw [rank,H.cost] at tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_decay hc)
    (Eventually.of_forall fun _ => eventMass_nonneg ..)
  filter_upwards [tail,(tendsto_log_atTop.comp size_atTop).eventually (eventually_ge_atTop 1)]
    with n hn hl
  have e : ((3:ℕ):ℝ) / gain J * log (size n) + v n = q n + s / size n := by
    unfold v reference a
    push_cast
    ring
  rw [e] at hn
  exact hn.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (neg_le_neg (le_mul_of_one_le_right hc.le hl)) (size_pos n).le))

theorem square_compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem Law.fixed_shift (H : Law J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hq : Peaks.Half (covers J) θ q)
    (s : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => mean J f n (q n + s / size n)) atTop
      (𝓝 ((f (x,x) + exp (s*(gain J*(1-x))) * f (1,1)) / (1 + exp (s*(gain J*(1-x)))))) := by
  let Q := fun n => q n + s / size n
  let g := fun p => f ((p - P J) / gain J,(p - P J) / gain J)
  have h := H.count.ha
  have hg : Continuous g := by unfold g; fun_prop
  have lim := jump.peaks.window ht hq s g hg
  have eq (u : ℝ) : g (P J + gain J * u) = f (u,u) := by
    unfold g
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h.ne']
  rw [eq,show g (P J+gain J) = f (1,1) by simpa using eq 1,
    show P J+gain J-(P J+gain J*x) = gain J*(1-x) by ring] at lim
  suffices close : Tendsto (fun n => mean J f n (Q n) - (covers J n).observe (Q n) g)
      atTop (𝓝 0) by
    simpa only [Q,sub_add_cancel,zero_add] using close.add lim
  obtain ⟨C,hC⟩ := square_compact.exists_bound_of_continuousOn hf.continuousOn
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hd,uniform⟩ := Metric.uniformContinuousOn_iff.mp
    (square_compact.uniformContinuousOn_of_continuous hf.continuousOn) (ε/2) (half_pos he)
  have tail := ((H.diagonal jump ht hq s hd).mul_const (2*C)).eventually_lt_const
    (show 0*(2*C) < ε/2 by linarith)
  filter_upwards [tail] with n hn
  let A := covers J n
  let B := Finset.univ.filter fun w => δ ≤ |X J n w - base.sheetFraction n w|
  have bd (w) : |f (pair J n w) - g (A.pressure w)| ≤ ε/2 + if w ∈ B then 2*C else 0 := by
    rw [show A.pressure w = _ from H.count.pressure n w,eq]
    have hv : (X J n w,X J n w) ∈ square := ⟨H.count.unit n w,H.count.unit n w⟩
    split
    · have a : |f (pair J n w)| ≤ C := hC _ (H.in_square n w)
      have b : |f (X J n w,X J n w)| ≤ C := hC _ hv
      exact (abs_sub ..).trans (by linarith)
    next no =>
      have near : |X J n w - base.sheetFraction n w| < δ :=
        lt_of_not_ge (fun e => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
      rw [add_zero,← Real.dist_eq]
      apply le_of_lt
      apply uniform _ (H.in_square n w) _ hv
      simpa [Prod.dist_eq,pair,max_lt_iff,Real.dist_eq,abs_sub_comm,hd] using near
  change A.eventMass (Q n) B * (2*C) < ε/2 at hn
  rw [Real.dist_eq,sub_zero,mean,observe,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs ..) ?_
  calc
    _ ≤ ∑ w, (A.prob (Q n) w * (ε/2) + if w ∈ B then A.prob (Q n) w * (2*C) else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← mul_sub,abs_mul,abs_of_pos (A.prob_pos ..)]
      simpa only [mul_add,mul_ite,mul_zero] using mul_le_mul_of_nonneg_left
        (bd w) (A.prob_pos (Q n) w).le
    _ = ε/2 + A.eventMass (Q n) B * (2*C) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,A.sum_prob,one_mul,← Finset.sum_filter]
      simp [eventMass,Finset.sum_mul]
    _ < ε := by linarith

private theorem change_order (H : Law J) (n : ℕ) (p a b : ℝ) (w : Wiring (Fin 6) (n+1)) :
    (covers J n).prob (p + a / size n) w ≤ exp (|a-b| * gain J) *
      (covers J n).prob (p + b / size n) w := by
  have h := H.count.ha
  have t := size_pos n
  have u := (covers J n).ratio {w} Finset.univ (p+b/size n) (p+a/size n)
    (|a-b| * gain J/size n) (by
      intro i _ j _
      rw [H.count.pressure,H.count.pressure,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
        ← sub_div,← mul_sub,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ t.le
      rw [mul_comm (gain J),← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h.le
      have bd : |X J n i - X J n j| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(H.count.unit n i).1,(H.count.unit n j).2],
          by linarith [(H.count.unit n i).2,(H.count.unit n j).1]⟩
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) bd)
  rw [mass_univ,mass_univ,mul_one,mul_one,show ((n+1:ℕ):ℝ) = size n from rfl,
    mul_div_cancel₀ _ t.ne'] at u
  simpa only [eventMass,Finset.sum_singleton] using u

/-- Any sequence of offsets on the 1/M scale converging to a finite real s. -/
theorem Law.sheet_window (H : Law J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hq : Peaks.Half (covers J) θ q)
    {a : ℕ → ℝ} {s : ℝ} (hs : Tendsto a atTop (𝓝 s))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => mean J f n (q n + a n / size n)) atTop
      (𝓝 ((f (x,x) + exp (s*(gain J*(1-x))) * f (1,1)) / (1 + exp (s*(gain J*(1-x)))))) := by
  obtain ⟨C,hC⟩ := square_compact.exists_bound_of_continuousOn hf.continuousOn
  let D := fun n => exp (|a n-s| * gain J)-1
  have zero : Tendsto (fun n => D n*(1+1)*|C|) atTop (𝓝 0) := by
    have lim := Real.continuous_exp.continuousAt.tendsto.comp ((hs.sub_const s).abs.mul_const (gain J))
    simpa [D,Function.comp_def] using (((lim.sub_const 1).mul_const (1+1)).mul_const |C|)
  suffices h : Tendsto (fun n => mean J f n (q n + a n / size n) -
      mean J f n (q n + s / size n)) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using h.add (H.fixed_shift jump ht hq s hf)
  refine squeeze_zero_norm (fun n => ?_) zero
  let A := covers J n
  let p := q n + a n / size n
  let r := q n + s / size n
  have hd : 0 ≤ D n := sub_nonneg.mpr (one_le_exp_iff.mpr
    (mul_nonneg (abs_nonneg _) H.count.ha.le))
  rw [Real.norm_eq_abs,mean,mean,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ w, D n*(A.prob p w+A.prob r w)*|C| := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← sub_mul,abs_mul]
      apply mul_le_mul _ ((hC _ (H.in_square n w)).trans (le_abs_self C))
        (abs_nonneg _) (mul_nonneg hd (add_nonneg (A.prob_pos ..).le (A.prob_pos ..).le))
      have ab : A.prob p w ≤ (D n+1)*A.prob r w := by
        unfold D
        rw [sub_add_cancel]
        exact change_order H n (q n) (a n) s w
      have ba : A.prob r w ≤ (D n+1)*A.prob p w := by
        unfold D
        rw [sub_add_cancel,abs_sub_comm]
        exact change_order H n (q n) s (a n) w
      exact abs_le.mpr ⟨by linarith [mul_nonneg hd (A.prob_pos r w).le],
        by linarith [mul_nonneg hd (A.prob_pos p w).le]⟩
    _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,A.sum_prob,A.sum_prob]

end IsingGraphCovers.Tetrahedron
