module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Paper VI, Proposition 5.6: arithmetic of the phases, positive jump atoms,
and continuity of the limit law. We separate the probabilistic input (splitting
off one independent Poisson coordinate) from the graph limit theorem. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVI

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology NNReal ENNReal

private theorem poisson_step (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k+1} * (k+1 : ℝ) =
      (poissonMeasure r).real {k} * r := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ,
    pow_succ]
  push_cast
  field_simp

/-- A mode, including the tie at positive integral rates. -/
theorem poisson_mode (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  rcases le_total k ⌊(r : ℝ)⌋₊ with h | h
  · suffices ∀ m : ℕ, k ≤ m → m ≤ ⌊(r : ℝ)⌋₊ →
        (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {m} from this _ h le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ n _ ih =>
      intro hn
      refine (ih (by omega)).trans ?_
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n+1 by positivity)
      rw [poisson_step]
      exact mul_le_mul_of_nonneg_left (by simpa using (Nat.le_floor_iff r.2).mp hn)
        measureReal_nonneg
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n+1 by positivity)
      rw [poisson_step]
      exact mul_le_mul_of_nonneg_left ((Nat.lt_floor_add_one (r : ℝ)).le.trans
        (by exact_mod_cast Nat.succ_le_succ hn)) measureReal_nonneg

theorem poisson_point_bound (r : ℝ≥0) {n : ℕ} (hn : 0 < n) :
    (poissonMeasure r).real {n} ≤ (√(2 * π * n))⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h : (r : ℝ) ≤ n * exp (r / (n : ℝ) - 1) := by
    rw [mul_comm, ← div_le_iff₀ hn']
    linarith [add_one_le_exp (r / (n : ℝ) - 1)]
  have hp : exp (-r) * (r : ℝ) ^ n ≤ (n / exp 1) ^ n := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r.2 h n) (exp_pos _).le).trans ?_
    rw [mul_pow, div_pow, ← exp_natCast_mul, ← exp_natCast_mul, mul_left_comm, ← exp_add,
      show -(r : ℝ) + n * (r / (n : ℝ) - 1) = -(n * 1 : ℝ) by field_simp; ring,
      exp_neg, div_eq_mul_inv]
  rw [poissonMeasure_real_singleton, div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (Stirling.le_factorial_stirling n)

/-- Uniform in the target integer, since the displayed mass is maximal. -/
theorem poisson_mode_tendsto_zero {r : ℕ → ℝ≥0}
    (hr : Tendsto (fun i => (r i : ℝ)) atTop atTop) :
    Tendsto (fun i => (poissonMeasure (r i)).real {⌊(r i : ℝ)⌋₊}) atTop (𝓝 0) := by
  have hf := tendsto_nat_floor_atTop.comp hr
  have hg : Tendsto (fun i => (⌊(r i : ℝ)⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sqrt_atTop.comp (hg.const_mul_atTop (show 0 < 2 * π by positivity))).inv_tendsto_atTop
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with i hi
  exact poisson_point_bound _ hi

/-- Product-law form of the independent decomposition `a V + remainder`. -/
def poissonSplit (μ : Measure ℝ) (a : ℝ) (r : ℝ≥0) : Prop :=
  ∃ ν : ProbabilityMeasure ℝ, μ = ((poissonMeasure r).prod (ν : Measure ℝ)).map
    (fun p : ℕ × ℝ => a * p.1 + p.2)

theorem poissonSplit_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℕ} {Y X : Ω → ℝ} {a : ℝ} {r : ℝ≥0}
    (hv : Measurable V) (hy : Measurable Y) (hl : P.map V = poissonMeasure r)
    (hi : IndepFun V Y P) (hx : X =ᵐ[P] fun ω => a * V ω + Y ω) :
    poissonSplit (P.map X) a r := by
  have hp : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hy MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ⟨⟨P.map Y, hp⟩, ?_⟩
  have he := hi.map_prod_eq_prod_map_map hv.aemeasurable hy.aemeasurable
  rw [hl] at he
  change P.map X = ((poissonMeasure r).prod (P.map Y)).map _
  rw [← he, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_congr hx

theorem poissonSplit.point_le {μ : Measure ℝ} {a : ℝ} {r : ℝ≥0}
    (h : poissonSplit μ a r) (ha : a ≠ 0) (x : ℝ) :
    μ {x} ≤ ENNReal.ofReal ((poissonMeasure r).real {⌊(r : ℝ)⌋₊}) := by
  obtain ⟨ν, rfl⟩ := h
  let f := fun p : ℕ × ℝ => a * p.1 + p.2
  have hm : Measurable f := by unfold f; fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton _),
    Measure.prod_apply_symm (hm (measurableSet_singleton _))]
  refine le_trans (lintegral_mono (g := fun _ =>
    ENNReal.ofReal ((poissonMeasure r).real {⌊(r : ℝ)⌋₊})) ?_) (by simp)
  intro y
  have hs : ((fun n : ℕ => (n,y)) ⁻¹' (f ⁻¹' {x})).Subsingleton := by
    intro i hi j hj
    change a * i + y = x at hi
    change a * j + y = x at hj
    exact_mod_cast mul_left_cancel₀ ha (add_right_cancel (hi.trans hj.symm))
  rcases hs.eq_empty_or_singleton with he | ⟨n, he⟩
  · simp [he]
  · dsimp only
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) {n})]
    exact ENNReal.ofReal_le_ofReal (poisson_mode r n)

theorem nullSingleton_of_poissonSplit {μ : Measure ℝ} {a : ℕ → ℝ} {r : ℕ → ℝ≥0}
    (ha : ∀ i, a i ≠ 0) (hr : Tendsto (fun i => (r i : ℝ)) atTop atTop)
    (h : ∀ i, poissonSplit μ (a i) (r i)) : NullSingletonClass μ := by
  constructor
  intro x
  apply nonpos_iff_eq_zero.mp
  have ht := ENNReal.tendsto_ofReal (poisson_mode_tendsto_zero hr)
  rw [ENNReal.ofReal_zero] at ht
  exact ge_of_tendsto' ht fun i => (h i).point_le (ha i) x

def latticeJump (q b η : ℝ) (i : ℤ) : ℝ := q ^ (1 + η - b * i)

/-- Use `c = 2b/(nd)` in the paper. -/
def latticeRate (q b c η : ℝ) (i : ℤ) : ℝ := c * q ^ (b * i - η)

def latticeLevy (q b c η : ℝ) : Measure ℝ :=
  Measure.sum fun i : ℤ => ENNReal.ofReal (latticeRate q b c η i) •
    (Measure.dirac (latticeJump q b η i) + Measure.dirac (-latticeJump q b η i))

theorem latticeLevy_atom_iff {q b c η x : ℝ} (hq : 0 < q) (hc : 0 < c) (hx : 0 < x) :
    latticeLevy q b c η {x} ≠ 0 ↔ ∃ i, latticeJump q b η i = x := by
  have hr (i : ℤ) : 0 < latticeRate q b c η i := by unfold latticeRate; positivity
  have hn (i : ℤ) : -latticeJump q b η i ≠ x :=
    ne_of_lt ((neg_neg_of_pos (show 0 < latticeJump q b η i by
      unfold latticeJump; positivity)).trans hx)
  rw [latticeLevy, Measure.sum_apply _ (measurableSet_singleton _), Ne,
    tsum_eq_zero_iff, not_forall]
  apply exists_congr
  intro i
  by_cases he : latticeJump q b η i = x
  · simp [he, ENNReal.ofReal_ne_zero_iff.mpr (hr i)]
  · simp [he, hn i]

theorem latticeJump_eq_iff {q b η ξ : ℝ} (hq : 1 < q) (i j : ℤ) :
    latticeJump q b η i = latticeJump q b ξ j ↔ η - ξ = b * ((i - j : ℤ) : ℝ) := by
  have hinj : Function.Injective (fun y : ℝ => q ^ y) :=
    (show StrictMono (fun y : ℝ => q ^ y) from fun _ _ h =>
      rpow_lt_rpow_of_exponent_lt hq h).injective
  unfold latticeJump
  rw [hinj.eq_iff]
  push_cast
  constructor <;> intro h <;> linarith

theorem latticeLevy_ne {q b c η ξ : ℝ} (hq : 1 < q) (hc : 0 < c)
    (hne : ∀ z : ℤ, η - ξ ≠ b * z) : latticeLevy q b c η ≠ latticeLevy q b c ξ := by
  have hq' : 0 < q := by linarith
  have hx : 0 < latticeJump q b η 0 := by unfold latticeJump; positivity
  have h := (latticeLevy_atom_iff (η := η) hq' hc hx).mpr ⟨0, rfl⟩
  intro he
  rw [he] at h
  obtain ⟨j, hj⟩ := (latticeLevy_atom_iff hq' hc hx).mp h
  exact hne _ ((latticeJump_eq_iff hq 0 j).mp hj.symm)

theorem latticeRate_atTop {q b c : ℝ} (hq : 1 < q) (hb : 0 < b) (hc : 0 < c) (η : ℝ) :
    Tendsto (fun i : ℕ => latticeRate q b c η i) atTop atTop := by
  simp only [latticeRate, Int.cast_natCast, sub_eq_add_neg]
  exact ((tendsto_rpow_atTop_of_base_gt_one q hq).comp
    (tendsto_atTop_add_const_right atTop (-η)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hb))).const_mul_atTop hc

theorem lattice_nullSingleton {μ : Measure ℝ} {q b c η : ℝ} (hq : 1 < q) (hb : 0 < b)
    (hc : 0 < c) (h : ∀ i : ℕ, poissonSplit μ (latticeJump q b η i)
      (latticeRate q b c η i).toNNReal) : NullSingletonClass μ := by
  have hq' : 0 < q := by linarith
  refine nullSingleton_of_poissonSplit (fun i => ?_) ?_ h
  · unfold latticeJump; positivity
  · have hp (i : ℕ) : 0 ≤ latticeRate q b c η i := by unfold latticeRate; positivity
    simp only [Real.coe_toNNReal _ (hp _)]
    exact latticeRate_atTop hq hb hc η

/-- Ceil rather than nearest integer keeps phase zero on the right side of the cut. -/
theorem lattice_subsequence {q b η : ℝ} (hq : 1 < q) (hb : 0 < b)
    (hη : 0 ≤ η) (hη' : η < b) :
    ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      Tendsto (fun j => logb q (M j) - b * ⌊logb q (M j) / b⌋) atTop (𝓝 η) := by
  let t := fun j : ℕ => q ^ (b * j + η)
  have ht : Tendsto t atTop atTop := (tendsto_rpow_atTop_of_base_gt_one q hq).comp
    (tendsto_atTop_add_const_right atTop η (tendsto_natCast_atTop_atTop.const_mul_atTop hb))
  refine ⟨fun j => ⌈t j⌉₊, tendsto_nat_ceil_atTop.comp ht, ?_⟩
  have hq' : 0 < q := by linarith
  have hp (j) : 0 < t j := by unfold t; positivity
  have hu (j) : 0 < (⌈t j⌉₊ : ℝ) := (hp j).trans_le (Nat.le_ceil _)
  have hl : Tendsto (fun j => logb q (⌈t j⌉₊ : ℝ) - b * j) atTop (𝓝 η) := by
    have hv := ((continuousAt_logb (b := q) one_ne_zero).tendsto.comp
      (tendsto_nat_ceil_div_atTop.comp ht)).add_const η
    rw [logb_one, zero_add] at hv
    refine hv.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply, logb_div (hu j).ne' (hp j).ne']
    unfold t
    rw [logb_rpow hq' hq.ne']
    ring
  refine hl.congr' ?_
  filter_upwards [hl.eventually (gt_mem_nhds hη')] with j hj
  have hlow := (strictMonoOn_logb hq).monotoneOn (show t j ∈ Ioi 0 from hp j)
    (show (⌈t j⌉₊ : ℝ) ∈ Ioi 0 from hu j) (Nat.le_ceil _)
  unfold t at hlow
  rw [logb_rpow hq' hq.ne'] at hlow
  have hf : ⌊logb q (⌈t j⌉₊ : ℝ) / b⌋ = (j : ℤ) := by
    rw [Int.floor_eq_iff, le_div_iff₀ hb, div_lt_iff₀ hb]
    push_cast
    change logb q (⌈t j⌉₊ : ℝ) - b * j < b at hj
    unfold t at hj ⊢
    constructor <;> linarith
  rw [hf, Int.cast_natCast]

/-- With `m = log_q(M/k)` and `L = b floor(m/b)`, the two exponential
factors in the normalized coefficient and intensity have reciprocal phases. -/
theorem lattice_parameters {q b c η : ℝ} (hq : 0 < q) {m L : ℕ → ℝ}
    (h : Tendsto (fun j => m j - L j) atTop (𝓝 η)) (i : ℤ) :
    Tendsto (fun j => q ^ (1 + m j - (L j + b * i))) atTop (𝓝 (latticeJump q b η i)) ∧
    Tendsto (fun j => c * q ^ (L j + b * i - m j)) atTop (𝓝 (latticeRate q b c η i)) := by
  constructor
  · refine (tendsto_const_nhds.rpow ((h.const_add 1).sub_const (b * i))
      (Or.inl hq.ne')).congr' (Eventually.of_forall fun j => ?_)
    congr 1
    ring
  · refine ((tendsto_const_nhds.rpow (h.const_sub (b * i))
      (Or.inl hq.ne')).const_mul c).congr' (Eventually.of_forall fun j => ?_)
    congr 2
    ring

/-- Rational cuts separate points. On any finite positive atom, almost all
points must give the same answer to every rational cut. -/
theorem real_noAtoms_of_nullSingleton (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : NoAtoms μ := by
  constructor
  intro s hs
  have : (ae (μ.restrict s)).NeBot := ae_neBot.mpr (by
    intro he
    exact hs.measure_ne_zero (by rw [← Measure.restrict_apply_univ, he]; simp))
  have hcuts : ∀ᵐ x ∂μ.restrict s, ∀ q : ℚ, x < (q : ℝ) ↔ μ (s ∩ Iio (q : ℝ)) ≠ 0 := by
    rw [ae_all_iff]
    intro q
    rcases hs.measure_eq_zero_or_eq (inter_subset_left (s := s) (t := Iio (q : ℝ))) with h | h
    · simp only [h, ne_eq, not_true_eq_false, iff_false]
      rw [ae_iff]
      simp only [not_not]
      change μ.restrict s (Iio (q : ℝ)) = 0
      rw [Measure.restrict_apply measurableSet_Iio, inter_comm, h]
    · simp only [h, ne_eq, hs.measure_ne_zero, not_false_eq_true, iff_true]
      rw [ae_iff]
      change μ.restrict s (Iio (q : ℝ))ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Iio.compl, inter_comm, ← sdiff_eq]
      apply (ENNReal.add_right_inj (measure_ne_top μ s)).mp
      rw [add_zero, ← h] -- compare the complementary cut
      exact (measure_inter_add_sdiff s measurableSet_Iio).trans h.symm
  obtain ⟨x, hx⟩ := hcuts.exists
  have hne : ∀ᵐ y ∂μ.restrict s, y ≠ x := by
    rw [ae_iff]
    simp
  obtain ⟨y, hy, hyx⟩ := (hcuts.and hne).exists
  rcases hyx.lt_or_gt with h | h
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge h₂.le) ((hx q).mpr ((hy q).mp h₁))
  · obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge h₂.le) ((hy q).mpr ((hx q).mp h₁))

theorem lattice_noAtoms {μ : Measure ℝ} [IsFiniteMeasure μ] {q b c η : ℝ}
    (hq : 1 < q) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ i : ℕ, poissonSplit μ (latticeJump q b η i)
      (latticeRate q b c η i).toNNReal) : NoAtoms μ := by
  have := lattice_nullSingleton hq hb hc h
  exact real_noAtoms_of_nullSingleton μ

/-- Portmanteau on the two open half-lines. No symmetry of the approximating
laws is required; the limiting law is assumed invariant under negation. -/
theorem lattice_sign_limits {μ : ProbabilityMeasure ℝ} {μs : ℕ → ProbabilityMeasure ℝ}
    (hw : Tendsto μs atTop (𝓝 μ)) (hs : (μ : Measure ℝ).map Neg.neg = μ)
    (h0 : (μ : Measure ℝ) {0} = 0) :
    Tendsto (fun i => (μs i : Measure ℝ).real (Ioi 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (μs i : Measure ℝ).real (Iio 0)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun i => (μs i : Measure ℝ).real {0}) atTop (𝓝 0) := by
  have he : (μ : Measure ℝ).real (Ioi 0) = (μ : Measure ℝ).real (Iio 0) := by
    rw [measureReal_def, measureReal_def, ← hs, Measure.map_apply (by fun_prop) measurableSet_Ioi,
      hs]
    simp
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun _ h k => (lt_asymm h k)
  have hu := measureReal_union (μ := (μ : Measure ℝ)) hd measurableSet_Ioi
  rw [Iio_union_Ioi, measureReal_compl (measurableSet_singleton _), probReal_univ,
    measureReal_def _ {0}, h0, ENNReal.toReal_zero] at hu
  have ht (s : Set ℝ) (hf : (μ : Measure ℝ) (frontier s) = 0) :
      Tendsto (fun i => (μs i : Measure ℝ).real s) atTop (𝓝 ((μ : Measure ℝ).real s)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hf)
  refine ⟨?_, ?_, ?_⟩
  · convert ht (Ioi 0) (by rw [frontier_Ioi, h0]) using 2
    linarith
  · convert ht (Iio 0) (by rw [frontier_Iio, h0]) using 2
    linarith
  · have h := ht {0} (measure_mono_null frontier_subset_closure
      (by rw [closure_singleton, h0]))
    rwa [measureReal_def _ {0}, h0, ENNReal.toReal_zero] at h

/-- Conditional nonconvergence at k = 1. The two external inputs are the
phase-wise graph limit and uniqueness of the associated Lévy measure. -/
theorem lattice_not_tendsto {q b c : ℝ} (hq : 1 < q) (hb : 0 < b) (hc : 0 < c)
    (μs : ℕ → ProbabilityMeasure ℝ) (law : ℝ → ProbabilityMeasure ℝ)
    (hlim : ∀ η ∈ Ico 0 b, ∀ M : ℕ → ℕ, Tendsto M atTop atTop →
      Tendsto (fun j => logb q (M j) - b * ⌊logb q (M j) / b⌋) atTop (𝓝 η) →
      Tendsto (μs ∘ M) atTop (𝓝 (law η)))
    (huniq : ∀ η ξ, law η = law ξ → latticeLevy q b c η = latticeLevy q b c ξ)
    (μ : ProbabilityMeasure ℝ) : ¬Tendsto μs atTop (𝓝 μ) := by
  intro ht
  have he (η : ℝ) (hη : η ∈ Ico 0 b) : law η = μ := by
    obtain ⟨M, hM, hp⟩ := lattice_subsequence hq hb hη.1 hη.2
    exact tendsto_nhds_unique (hlim η hη M hM hp) (ht.comp hM)
  have hne (z : ℤ) : b / 2 - 0 ≠ b * z := by
    intro hz
    rcases le_or_gt z 0 with h | h
    · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith
  exact latticeLevy_ne hq hc hne (huniq _ _
    ((he (b/2) ⟨by linarith, by linarith⟩).trans (he 0 ⟨le_rfl, hb⟩).symm))

end IsingGraphCovers.PaperVI
