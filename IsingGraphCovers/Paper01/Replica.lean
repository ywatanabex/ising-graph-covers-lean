module
public import IsingGraphCovers.Paper01.TheoremA
public import Mathlib.Topology.MetricSpace.Contracting

/-! Local convergence of the actual finite replica partition functions at
a half-probability center (Theorems A(e) and C(d)). -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Metric
open scoped Topology NNReal
variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ensemble M Ω)

def test (q : ℝ) (f : ℝ → ℂ) := ∑ i, (A.prob q i : ℂ) * f (A.pressure i)

def scaledReplica (q : ℝ) (z : ℂ) :=
  A.test q (fun x => Complex.exp (z*x))

/-- The normalizing factor is constant in the complex coordinate z. -/
theorem replica_factor (q : ℝ) (z : ℂ) :
    A.replica (q + z/(M : ℂ)) = (A.moment q : ℂ) * A.scaledReplica q z := by
  have ht : (A.total q : ℂ) ≠ 0 := by exact_mod_cast (A.total_pos q).ne'
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have id (i : Ω) :
      Complex.exp (((q : ℂ) + z/M) * Real.log (A.Z i)) =
      (A.weight q i : ℂ) * Complex.exp (z * (A.pressure i : ℂ)) := by
    unfold weight pressure
    rw [Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    field_simp
  unfold replica moment scaledReplica test prob
  push_cast
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [id]
  field_simp

theorem replica_zeros (q : ℝ) (z : ℂ) :
    A.replica (q + z/(M : ℂ)) = 0 ↔ A.scaledReplica q z = 0 := by
  have hp : 0 < A.moment q := div_pos (A.total_pos q) (by positivity)
  rw [A.replica_factor,mul_eq_zero,or_iff_right (show (A.moment q : ℂ) ≠ 0 by exact_mod_cast hp.ne')]

omit [Nonempty Ω] in
theorem scaled_deriv (q : ℝ) (z : ℂ) :
    HasDerivAt (A.scaledReplica q)
      (A.test q (fun x => (x : ℂ) * Complex.exp (z*x))) z := by
  unfold scaledReplica test
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have hd := ((hasDerivAt_id' z).mul_const (A.pressure i : ℂ)).cexp
  simpa [mul_comm] using hd

theorem test_bound (q : ℝ) (f g : ℝ → ℂ) {ε : ℝ}
    (hg : ∀ i, dist (f (A.pressure i)) (g (A.pressure i)) ≤ ε) :
    dist (A.test q f) (A.test q g) ≤ ε := by
  unfold test
  rw [dist_eq_norm,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i, A.prob q i * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (A.prob_pos ..).le,
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hg i) (A.prob_pos ..).le
    _ = ε := by rw [← Finset.sum_mul,A.sum_prob,one_mul]

namespace Peaks
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {c q : ℕ → ℝ} {l h θ : ℝ}

theorem complex_limit (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun n => (B n).test (q n) f) atTop (𝓝 ((f l + f h)/2)) := by
  have R := H.equal_limit ht hq _ (Complex.continuous_re.comp hf)
  have I := H.equal_limit ht hq _ (Complex.continuous_im.comp hf)
  have lim := R.ofReal.add (I.ofReal.mul_const Complex.I)
  have eq (n : ℕ) : (B n).test (q n) f =
      ((B n).observe (q n) (Complex.re ∘ f) : ℂ) +
      ((B n).observe (q n) (Complex.im ∘ f) : ℂ) * Complex.I := by
    unfold test observe
    push_cast
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,mul_assoc,← mul_add,Complex.re_add_im]
  simp_rw [eq]
  convert lim using 2
  simp only [Function.comp_apply]
  push_cast
  linear_combination (Complex.re_add_im (f l)) * (-1/2:ℂ) + (Complex.re_add_im (f h)) * (-1/2:ℂ)

theorem uniform_test (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    (f : ℂ × ℝ → ℂ) (hf : Continuous f) :
    TendstoLocallyUniformly
      (fun n z => (B n).test (q n) (fun x => f (z,x)))
      (fun z => (f (z,l) + f (z,h))/2) atTop := by
  obtain ⟨C,hC,hb⟩ := H.bounded
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε he z => ?_
  have he' := show 0 < ε/3 by positivity
  have cp := (isCompact_closedBall z 1).prod (isCompact_Icc (a := -C) (b := C))
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (cp.uniformContinuousOn_of_continuous hf.continuousOn) _ he'
  have pt := H.complex_limit ht hq (f := fun x => f (z,x)) (by fun_prop)
  have cont : Continuous (fun w => (f (w,l) + f (w,h))/2) := by fun_prop
  let L := fun w => (f (w,l) + f (w,h))/2
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := z)) _ he'
  refine ⟨ball z (min 1 (min r δ)), ball_mem_nhds z (by positivity), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp pt _ he'] with n hn w hw
  obtain ⟨hw1,hwr,hwδ⟩ := (lt_min_iff.mp (mem_ball.mp hw)).imp_right lt_min_iff.mp
  have hdiff : dist ((B n).test (q n) (fun x => f (z,x)))
      ((B n).test (q n) (fun x => f (w,x))) ≤ ε/3 := by
    apply test_bound
    intro i
    apply le_of_lt
    have hx : (B n).pressure i ∈ Icc (-C) C := abs_le.mp (hb n i)
    refine hu _ ⟨mem_closedBall_self zero_le_one,hx⟩ _ ⟨mem_closedBall.mpr hw1.le,hx⟩ ?_
    simp [Prod.dist_eq,dist_comm z w,hwδ]
  apply lt_of_le_of_lt (dist_triangle _ (L z) _)
  have hi := dist_triangle (L z) ((B n).test (q n) (fun x => f (z,x)))
    ((B n).test (q n) (fun x => f (w,x)))
  have hw' : dist (L w) (L z) < ε/3 := hr' hwr
  rw [dist_comm] at hn
  change dist (L z) _ < _ at hn
  change dist (L w) (L z) + _ < _
  linarith


theorem replica_limit (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q) :
    TendstoLocallyUniformly (fun n => (B n).scaledReplica (q n))
      (fun z => (Complex.exp (z*l) + Complex.exp (z*h))/2) atTop :=
  H.uniform_test ht hq (fun p => Complex.exp (p.1*p.2)) (by fun_prop)

theorem derivative_limit (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q) :
    TendstoLocallyUniformly (fun n => deriv ((B n).scaledReplica (q n)))
      (fun z => (l * Complex.exp (z*l) + h * Complex.exp (z*h))/2) atTop := by
  have eq (n : ℕ) : deriv ((B n).scaledReplica (q n)) =
      fun z => (B n).test (q n) (fun x => (x : ℂ) * Complex.exp (z*x)) :=
    funext fun z => ((B n).scaled_deriv (q n) z).deriv
  simp_rw [eq]
  exact H.uniform_test ht hq (fun p => p.2 * Complex.exp (p.1*p.2)) (by fun_prop)

end Peaks
end IsingGraphCovers.Ensemble
