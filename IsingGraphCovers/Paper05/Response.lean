module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic

/-! Paper V, B → D. Work with the germ of a logarithm, not a global branch. -/
public section
noncomputable section
open Filter Topology
namespace IsingGraphCovers.PaperV

@[expose] def jet (k : ℕ) (f : ℂ → ℂ) := iteratedDeriv k f 0

/-- Local chain rule: no assumption on the pressure outside the zero-free disc. -/
theorem scaled_jet {L p : ℂ → ℂ} {N b : ℂ} (hp : AnalyticAt ℂ p 0)
    (h : L =ᶠ[𝓝 0] fun w => N * p (b*w)) (k : ℕ) :
    jet k L = N * b^k * jet k p := by
  induction k generalizing L p N with
  | zero => simpa [jet] using h.eq_of_nhds
  | succ k ih =>
    have ht : Tendsto (fun w => b*w) (𝓝 (0:ℂ)) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ => b*w) := by fun_prop
      simpa using hc.tendsto 0
    have hd : deriv L =ᶠ[𝓝 0] fun w => (N*b) * deriv p (b*w) := by
      filter_upwards [h.deriv, ht.eventually hp.eventually_analyticAt] with w hw ha
      have hdw : HasDerivAt (fun y => N * p (b*y)) (N * (deriv p (b*w) * (b*1))) w :=
        (ha.differentiableAt.hasDerivAt.comp w ((hasDerivAt_id' w).const_mul b)).const_mul N
      rw [hw, hdw.deriv]
      ring
    unfold jet at *
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ih hp.deriv hd]
    ring

theorem odd_jet {Q : ℂ → ℂ} (ha : AnalyticAt ℂ Q 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), Q w = Q (-w)) (n : ℕ) : jet (2*n+1) Q = 0 := by
  have h := scaled_jet (L := Q) (N := 1) (b := -1) ha
    (by simpa [Filter.EventuallyEq] using he) (2*n+1)
  rw [pow_add, pow_mul] at h
  norm_num at h
  linear_combination h / 2

theorem jet_limit {ι : Type} {l : Filter ι} {U : Set ℂ} (ho : IsOpen U) (hz : 0 ∈ U)
    {Q : ι → ℂ → ℂ} {F : ℂ → ℂ} (h : TendstoLocallyUniformlyOn Q F l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U) (k : ℕ) :
    Tendsto (fun i => jet k (Q i)) l (𝓝 (jet k F)) := by
  have aux : TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (Q i))
      (iteratedDeriv k F) l U ∧
      ∀ᶠ i in l, DifferentiableOn ℂ (iteratedDeriv k (Q i)) U := by
    induction k with
    | zero => simpa using And.intro h hd
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨ih.1.deriv ih.2 ho, ih.2.mono fun _ hi => hi.deriv ho⟩
  exact aux.1.tendsto_at hz

structure LogGerm (Q L : ℂ → ℂ) : Prop where
  normalized : Q 0 = 1
  analytic : AnalyticAt ℂ Q 0
  logAnalytic : AnalyticAt ℂ L 0
  equation : deriv Q =ᶠ[𝓝 0] Q * deriv L
  odd₁ : jet 1 Q = 0
  odd₃ : jet 3 Q = 0
  odd₅ : jet 5 Q = 0

theorem logGerm_of_even {Q L : ℂ → ℂ} (hq : Q 0 = 1)
    (ha : AnalyticAt ℂ Q 0) (hl : AnalyticAt ℂ L 0)
    (he : ∀ᶠ w in 𝓝 (0:ℂ), Q w = Q (-w)) (hexp : Q =ᶠ[𝓝 0] fun w => Complex.exp (L w)) :
    LogGerm Q L := by
  refine ⟨hq,ha,hl,?_,odd_jet ha he 0,odd_jet ha he 1,odd_jet ha he 2⟩
  filter_upwards [hexp, hexp.deriv, hl.eventually_analyticAt] with w hw hd hw'
  rw [Pi.mul_apply, hw, hd, hw'.differentiableAt.hasDerivAt.cexp.deriv]

theorem LogGerm.recurrence {Q L : ℂ → ℂ} (h : LogGerm Q L) (n : ℕ) :
    jet (n+1) Q = ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℂ) * jet i Q * jet (n-i+1) L := by
  unfold jet
  rw [iteratedDeriv_succ', (h.equation.iteratedDeriv n).eq_of_nhds,
    iteratedDeriv_mul (h.analytic.contDiffAt) (h.logAnalytic.deriv.contDiffAt)]
  simp only [iteratedDeriv_succ' (n := n - _)]

theorem LogGerm.responses {Q L : ℂ → ℂ} (h : LogGerm Q L) :
    jet 2 L = jet 2 Q ∧
    jet 4 L = jet 4 Q - 3 * jet 2 Q ^ 2 ∧
    jet 6 L = jet 6 Q - 15 * jet 2 Q * jet 4 Q + 30 * jet 2 Q ^ 3 := by
  have h0 : jet 0 Q = 1 := by simpa [jet] using h.normalized
  have a := h.recurrence 1
  have b := h.recurrence 3
  have c := h.recurrence 5
  norm_num [Finset.sum_range_succ, Nat.choose, h0, h.odd₁, h.odd₃, h.odd₅] at a b c
  rw [a] at b c ⊢
  rw [b] at c ⊢
  rw [c]
  exact ⟨rfl, by ring, by ring⟩

/-- The input moments give F(-D w²)/F(0) coefficients -Dμ, D²/8, -D³μ/8.
Taking D=0 also covers the constant limit. -/
theorem response_limit {ι : Type} {l : Filter ι} {U : Set ℂ} (ho : IsOpen U) (hz : 0 ∈ U)
    {Q L : ι → ℂ → ℂ} {F : ℂ → ℂ} (h : TendstoLocallyUniformlyOn Q F l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U)
    (hg : ∀ᶠ i in l, LogGerm (Q i) (L i)) (D μ : ℂ)
    (h2 : jet 2 F = -2 * D * μ) (h4 : jet 4 F = 3 * D^2)
    (h6 : jet 6 F = -90 * D^3 * μ) :
    Tendsto (fun i => jet 2 (L i)) l (𝓝 (-2 * D * μ)) ∧
    Tendsto (fun i => jet 4 (L i)) l (𝓝 (12 * D^2 * (1/4 - μ^2))) ∧
    Tendsto (fun i => jet 6 (L i)) l (𝓝 (-240 * D^3 * μ^3)) := by
  have a := jet_limit ho hz h hd 2
  have b := jet_limit ho hz h hd 4
  have c := jet_limit ho hz h hd 6
  rw [h2] at a
  rw [h4] at b
  rw [h6] at c
  refine ⟨a.congr' (hg.mono fun _ hi => hi.responses.1.symm), ?_, ?_⟩
  · have t := b.sub ((tendsto_const_nhds (x := (3 : ℂ))).mul (a.pow 2))
    rw [show 3 * D^2 - 3 * (-2 * D * μ)^2 = 12 * D^2 * (1/4 - μ^2) by ring] at t
    exact t.congr' (hg.mono fun _ hi => hi.responses.2.1.symm)
  · have t := (c.sub (((tendsto_const_nhds (x := (15 : ℂ))).mul a).mul b)).add
      ((tendsto_const_nhds (x := (30 : ℂ))).mul (a.pow 3))
    rw [show -90 * D^3 * μ - 15 * (-2 * D * μ) * (3 * D^2) + 30 * (-2 * D * μ)^3 =
      -240 * D^3 * μ^3 by ring] at t
    exact t.congr' (hg.mono fun _ hi => hi.responses.2.2.symm)

end IsingGraphCovers.PaperV
