module
public import IsingGraphCovers.Paper04.Response
public import IsingGraphCovers.Paper04.Barrier

/-! The common tangent for the law on all covers and the analytic maximum
of the connected variational problem. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Set Ensemble Filter
open scoped Topology
variable {J x y : ℝ}

def line (x y : ℝ) := Rate.rate 3 (Count.critical 3 x) 1 - Count.critical 3 x * y

theorem barrier_eq (x y : ℝ) : barrier x y = line x y - Rate.rate 3 0 y := by
  unfold barrier line Rate.rate
  ring

theorem line_concave (x : ℝ) : ConcaveOn ℝ (Icc (0:ℝ) 1) (line x) := by
  refine ⟨convex_Icc ..,?_⟩
  intro u _ v _ a b _ _ e
  simp only [line,smul_eq_mul]
  apply le_of_eq
  linear_combination (Rate.rate 3 (Count.critical 3 x) 1)*e

theorem Jump.majorant (H : Jump J x) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Rate.rate 3 0 v ≤ line x v := by
  have h := (H.optimal v hv).1
  rwa [barrier_eq,sub_nonneg] at h

/-- At each point between the phases the affine majorant is the smallest
possible value of any concave majorant on the entire interval. -/
theorem Jump.least (H : Jump J x) (hy : y ∈ Icc x 1) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0:ℝ) 1) f)
    (h : ∀ v ∈ Icc (0:ℝ) 1, Rate.rate 3 0 v ≤ f v) : line x y ≤ f y := by
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨H.small.1.le,by linarith [H.small.2]⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have touch (v) (hv : v ∈ Icc (0:ℝ) 1) (e : v = x ∨ v = 1) : line x v ≤ f v := by
    have z := (H.optimal v hv).2.mpr e
    rw [barrier_eq,sub_eq_zero] at z
    exact z.trans_le (h v hv)
  have pos : 0 < 1-x := by linarith [H.small.2]
  let a := (1-y)/(1-x)
  let b := (y-x)/(1-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.2) pos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy.1) pos.le
  have s : a+b = 1 := by unfold a b; field_simp; ring
  have e : a*x + b*1 = y := by unfold a b; field_simp; ring
  have u := hf.2 hx h1 ha hb s
  simp only [smul_eq_mul,e] at u
  apply le_trans _ ((add_le_add (mul_le_mul_of_nonneg_left (touch x hx (.inl rfl)) ha)
    (mul_le_mul_of_nonneg_left (touch 1 h1 (.inr rfl)) hb)).trans u)
  apply le_of_eq
  unfold line
  linear_combination -(Rate.rate 3 (Count.critical 3 x) 1)*s + Count.critical 3 x*e

def maximum (c : ℝ) := score c (response c)

theorem maximum_analytic (c : ℝ) : AnalyticAt ℝ maximum c := by
  have h := response_analytic c
  obtain ⟨a,b⟩ := response_mem c
  unfold maximum score
  fun_prop (disch := linarith)

/-- The derivative of the optimized score is the diamond density. -/
theorem maximum_deriv (c : ℝ) : HasDerivAt maximum (response c) c := by
  let v := deriv response c
  have d : HasDerivAt response v c := (response_analytic c).differentiableAt.hasDerivAt
  have u := ((stationary c).comp c d).add (((hasDerivAt_id' c).sub_const c).mul d)
  have eq : maximum = (score c ∘ response) + (fun x => x-c) * response := by
    ext x
    simp only [maximum,score,Pi.add_apply,Pi.mul_apply,Function.comp_apply]
    ring
  rw [eq]
  simpa using u

theorem stability {c : ℝ} {u v : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 c))
    (hv : ∀ n, v n ∈ Icc (0:ℝ) 1)
    (near : Tendsto (fun n => maximum (u n) - score (u n) (v n)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 (response c)) := by
  have shift : Tendsto (fun n => (u n-c)*v n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => show ‖(u n-c)*v n‖ ≤ |u n-c| by
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hv n).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv n).2)
    simpa using (hu.sub_const c).abs
  have lim : Tendsto (fun n => score c (v n)) atTop (𝓝 (maximum c)) := by
    have h := ((((maximum_analytic c).continuousAt.tendsto.comp hu).sub near).sub shift)
    rw [sub_zero,sub_zero] at h
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply,score]
    ring
  rw [Metric.tendsto_nhds]
  intro ε he
  let A := Icc (0:ℝ) 1 \ Metric.ball (response c) ε
  have compact : IsCompact A := isCompact_Icc.diff Metric.isOpen_ball
  by_cases h : A.Nonempty
  · obtain ⟨w,hw,best⟩ := compact.exists_isMaxOn h (score_continuous c).continuousOn
    have lt := unique_maximum c hw.1 (fun e => hw.2 (e.symm ▸ Metric.mem_ball_self he))
    filter_upwards [lim.eventually_const_lt lt] with n hn
    exact by_contra fun no => hn.not_ge (best (show v n ∈ A from ⟨hv n,no⟩))
  exact Eventually.of_forall fun n => by_contra fun no => h ⟨v n,hv n,no⟩

end IsingGraphCovers.Tetrahedron
