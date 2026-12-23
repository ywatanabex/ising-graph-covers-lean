module

public import IsingGraphCovers.Paper06.Kernel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The two-coupling example. The analytic expansion of the cavity
solution at criticality is input, not the separation of its slopes. -/
@[expose] public noncomputable section
open Set Filter Topology
namespace IsingGraphCovers.PaperVI.K4

def response (θ C : ℝ) := 4*C / (1-Real.exp (-4*θ*C))

theorem response_strict {θ : ℝ} (hl : 0 < θ) :
    StrictMonoOn (response θ) (Ioi 0) := by
  have den (x : ℝ) (hx : 0 < x) : 0 < 1-Real.exp (-4*θ*x) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hl hx]))
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (response θ)
        ((4 * (1-Real.exp (-4*θ*x)) + 4*x*(Real.exp (-4*θ*x)*(-4*θ))) /
          (1-Real.exp (-4*θ*x))^2) x := by
    have h := ((hasDerivAt_id' x).const_mul 4).div
      ((((hasDerivAt_id' x).const_mul (-4*θ)).exp).const_sub 1) (den x hx).ne'
    convert h using 1
    · rfl
    · ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x hx').deriv]
  apply div_pos _ (sq_pos_of_pos (den x hx'))
  have h := Real.add_one_lt_exp (show 4*θ*x ≠ 0 by positivity)
  rw [show -4*θ*x = -(4*θ*x) by ring, Real.exp_neg]
  field_simp
  linarith

/-- `s` is minus a quarter of the derivative of the squared total angle.
The positive coefficients are those of the differentiated Perron equation. -/
theorem slopes {θ A B u v s a b L₁ L₂ : ℝ}
    (hl : 0 < θ) (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B)
    (hu : u = 0 → s = response θ A) (hv : v = 0 → s = response θ B)
    (ha : 0 < a) (hb : 0 < b) (hp : a*u + b*v = 0)
    (h₁ : L₁ < 0) (h₂ : L₂ < 0) :
    u*v < 0 ∧ (u*L₂ - L₁*v)/L₂^2 ≠ 0 := by
  have hn : u ≠ 0 := by
    intro h
    have e : v = 0 := (mul_eq_zero.mp (by simpa [h] using hp : b*v = 0)).resolve_left hb.ne'
    exact hne ((response_strict hl).injOn hA hB ((hu h).symm.trans (hv e)))
  have neg : u*v < 0 := by
    apply neg_of_mul_neg_left _ hb.le
    have h : b*(u*v) = -(a*u^2) := by linear_combination u*hp
    rw [mul_comm,h]; exact neg_neg_of_pos (mul_pos ha (sq_pos_of_ne_zero hn))
  refine ⟨neg, div_ne_zero (sub_ne_zero.mpr ?_) (pow_ne_zero 2 h₂.ne)⟩
  intro he
  rcases mul_neg_iff.mp neg with ⟨h,k⟩ | ⟨h,k⟩
  · nlinarith [mul_neg_of_pos_of_neg h h₂,mul_pos_of_neg_of_neg h₁ k]
  · nlinarith [mul_pos_of_neg_of_neg h h₂,mul_neg_of_neg_of_pos h₁ k]

/-- Matching `01,23`. The all-B cycle is 0-2-1-3-0; the alternating
cycle is 0-1-2-3-0. A common lattice forces a rational log ratio. -/
def commonLattice (x y : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ m n : ℤ, -4*y = m*d ∧ -2*(x+y) = n*d

theorem countable_exceptions {s : Set ℝ} {x y : ℝ → ℝ}
    (hn : ∀ t ∈ s, y t < 0) (hi : InjOn (fun t => x t / y t) s) :
    {t ∈ s | commonLattice (x t) (y t)}.Countable := by
  let f : ℤ × ℤ → ℝ := fun p => (2*p.2 : ℝ)/p.1 - 1
  apply MapsTo.countable_of_injOn (f := fun t => x t / y t)
    (t := range f) _ (hi.mono (sep_subset _ _)) (countable_range f)
  rintro t ⟨ht,d,hd,m,n,hm,he⟩
  have hy := hn t ht
  have hm' : (m:ℝ) ≠ 0 := by intro h; rw [h] at hm; linarith
  refine ⟨(m,n),?_⟩
  change 2*(n:ℝ)/m - 1 = x t / y t
  have e : (n:ℝ)*d = -2*(x t+y t) := he.symm
  have e' : (m:ℝ)*d = -4*y t := hm.symm
  field_simp [hy.ne]
  apply mul_right_cancel₀ hd.ne'
  linear_combination 2*y t*e - (y t+x t)*e'

variable {D : Type} [Fintype D] {allowed : D → D → Prop}

/-- Use the strict derivatives of the continued log weights at criticality.
On the open interval just below it both the B-weight and the cost ratio
are injective. The interval excludes the critical point itself. -/
theorem left_interval {θ A B u v s a b : ℝ} {x y : ℝ → ℝ}
    (hl : 0 < θ) (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B)
    (hu : u = 0 → s = response θ A) (hv : v = 0 → s = response θ B)
    (ha : 0 < a) (hb : 0 < b) (hp : a*u + b*v = 0)
    (hx : HasStrictDerivAt x u θ) (hy : HasStrictDerivAt y v θ)
    (h₁ : x θ < 0) (h₂ : y θ < 0) :
    ∃ δ > 0, δ < θ ∧ InjOn y (Ioo (θ-δ) θ) ∧
      {t ∈ Ioo (θ-δ) θ | commonLattice (x t) (y t)}.Countable := by
  obtain ⟨hneg,hdiv⟩ := slopes hl hA hB hne hu hv ha hb hp h₁ h₂
  have hv' : v ≠ 0 := by intro e; simp [e] at hneg
  have hy' := hy.eventually_left_inverse hv'
  have hr := (hx.fun_div hy h₂.ne).eventually_left_inverse hdiv
  have h := (hy'.and hr).and (hy.hasDerivAt.continuousAt.eventually (gt_mem_nhds h₂))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp h
  let δ := min ε (θ/2)
  have hd : 0 < δ := lt_min hε (half_pos hl)
  have hs : Ioo (θ-δ) θ ⊆ Metric.ball θ ε := by
    intro t ht
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2,show δ ≤ ε from min_le_left _ _]
  refine ⟨δ,hd,lt_of_le_of_lt (min_le_right _ _) (half_lt_self hl),?_,
    countable_exceptions (fun t ht => (hsub (hs ht)).2) ?_⟩
  · intro i hi j hj e
    exact ((hsub (hs hi)).1.1).symm.trans (e ▸ (hsub (hs hj)).1.1)
  · intro i hi j hj e
    change x i / y i = x j / y j at e
    exact ((hsub (hs hi)).1.2).symm.trans (by rw [e]; exact (hsub (hs hj)).1.2)

theorem four_cycle (X : Walk allowed) {a b c d : D}
    (hab : allowed a b) (hbc : allowed b c) (hcd : allowed c d) (hda : allowed d a) :
    X.P a b * X.P b c * X.P c d * X.P d a = X.β a * X.β b * X.β c * X.β d := by
  rw [X.step _ _ hab,X.step _ _ hbc,X.step _ _ hcd,X.step _ _ hda]
  have ha := X.perron_pos a
  have hb := X.perron_pos b
  have hc := X.perron_pos c
  have hd := X.perron_pos d
  field_simp

theorem kernels_injective {s : Set ℝ} (X : ℝ → Walk allowed) {a b c d : D}
    (hab : allowed a b) (hbc : allowed b c) (hcd : allowed c d) (hda : allowed d a)
    (same : ∀ t ∈ s, (X t).β b = (X t).β a ∧ (X t).β c = (X t).β a ∧
      (X t).β d = (X t).β a) (hi : InjOn (fun t => (X t).β a) s) :
    InjOn (fun t => (X t).P) s := by
  have h (t : ℝ) (ht : t ∈ s) :
      (X t).P a b * (X t).P b c * (X t).P c d * (X t).P d a = (X t).β a ^ 4 := by
    obtain ⟨hb,hc,hd⟩ := same t ht
    rw [four_cycle _ hab hbc hcd hda,hb,hc,hd]; ring
  intro u hu v hv he
  change (X u).P = (X v).P at he
  apply hi hu hv
  apply (pow_left_inj₀ (X u |>.beta_pos a).le (X v |>.beta_pos a).le (by decide : 4 ≠ 0)).mp
  rw [← h u hu, ← h v hv,he]

/-- A nonzero derivative of a closed log-probability forces a positive
Fisher scalar, since all four allowed transitions have positive mass. -/
theorem information_pos (X : Walk allowed) (p : D → ℝ) (hp : ∀ i, 0 < p i)
    (ψ : D → D → ℝ) {a b c d : D}
    (hab : allowed a b) (hbc : allowed b c) (hcd : allowed c d) (hda : allowed d a)
    (hne : ψ a b + ψ b c + ψ c d + ψ d a ≠ 0) :
    0 < ∑ i, ∑ j, p i * X.P i j * (ψ i j)^2 := by
  obtain ⟨i,j,hij,hψ⟩ : ∃ i j, allowed i j ∧ ψ i j ≠ 0 := by
    by_contra! he
    exact hne (by rw [he _ _ hab,he _ _ hbc,he _ _ hcd,he _ _ hda]; ring)
  have hn (i j : D) : 0 ≤ p i * X.P i j * (ψ i j)^2 :=
    mul_nonneg (mul_nonneg (hp i).le (X.nonneg i j)) (sq_nonneg _)
  exact Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => hn x y)
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun y _ => hn i y)
      ⟨j,Finset.mem_univ _,mul_pos (mul_pos (hp i) (X.pos hij)) (sq_pos_of_ne_zero hψ)⟩⟩

end IsingGraphCovers.PaperVI.K4
