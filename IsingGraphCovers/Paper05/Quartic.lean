module

public import IsingGraphCovers.Paper05.Response
public import IsingGraphCovers.Paper05.Probability
public import IsingGraphCovers.Paper05.Zeros
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Paper V, D. Use the normalized quartic integral's differential equation
as input. No interchange of limits and integration is assumed in Lean. -/
public section
noncomputable section
open Filter Topology MeasureTheory
namespace IsingGraphCovers.PaperV

@[expose] def profile (D : ℂ) (f : ℂ → ℂ) (w : ℂ) := f (-D*w^2)

/-- A double zero would force every derivative to vanish by the ODE.
The entire Taylor expansion would then contradict normalization. -/
theorem quartic_simple {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {z : ℂ} (hz : f z = 0) : deriv f z ≠ 0 := by
  intro hd
  have eq : deriv (deriv f) = fun x => (1/4 : ℂ) *
      (((fun y : ℂ => 2*y) * deriv f + f) x) := by
    funext x
    rw [ode, Pi.add_apply, Pi.mul_apply]; ring
  have vanish (n : ℕ) : iteratedDeriv n f z = 0 ∧ iteratedDeriv n (deriv f) z = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa using And.intro hz hd
      | succ n =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', eq, iteratedDeriv_const_mul_field]
        have ha := hf.analyticAt z
        have hb : AnalyticAt ℂ (fun y : ℂ => 2*y) z := by fun_prop
        rw [iteratedDeriv_add (hb.mul ha.deriv).contDiffAt ha.contDiffAt,
          iteratedDeriv_mul hb.contDiffAt ha.deriv.contDiffAt, (ih n (by omega)).1]
        refine ⟨(ih n (by omega)).2, ?_⟩
        rw [Finset.sum_eq_zero, zero_add, mul_zero]
        intro i _
        rw [(ih (n-i) (by omega)).2, mul_zero]
  have h := Complex.taylorSeries_eq_of_entire hf z 0
  simp [fun n => (vanish n).1, h0] at h

theorem profile_simple {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {D w : ℂ} (hw : profile D f w = 0) : deriv (profile D f) w ≠ 0 := by
  have hD : D ≠ 0 := by rintro rfl; simp [profile,h0] at hw
  have hn : w ≠ 0 := by rintro rfl; simp [profile,h0] at hw
  have h : HasDerivAt (profile D f) (deriv f (-D*w^2) * (-D * (2*w))) w := by
    have h' : HasDerivAt (fun y : ℂ => -D*y^2) (-D * (2*w)) w := by
      simpa using ((hasDerivAt_id' w).pow 2).const_mul (-D)
    exact (hf _).hasDerivAt.comp w h'
  rw [h.deriv]
  exact mul_ne_zero (quartic_simple hf h0 ode (z := -D*w^2) hw)
    (mul_ne_zero (neg_ne_zero.mpr hD) (mul_ne_zero (by norm_num) hn))

open Set in
theorem profile_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (D : ℂ) {K : Set ℂ} (hk : IsCompact K) :
    {w ∈ K | profile D f w = 0}.Finite := by
  have ha : AnalyticOnNhd ℂ (profile D f) univ := by
    intro w _
    exact (show Differentiable ℂ (profile D f) by unfold profile; fun_prop).analyticAt w
  have h := ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ
  have he : {w | profile D f w ≠ 0} ∈ codiscreteWithin K := by
    apply codiscreteWithin_mono (subset_univ K)
    exact h.resolve_left (fun e => by simpa [profile,h0] using e (mem_univ 0))
  exact (hk.finite_sdiff_of_mem_codiscreteWithin he).subset fun _ hw => ⟨hw.1,fun hn => hn hw.2⟩

/-- C(a) on a compact window, indexed by the actual zeros of the limit.
No input list, finiteness hypothesis or simplicity hypothesis is needed. -/
theorem quartic_matching {ι : Type} {l : Filter ι} {Q : ι → ℂ → ℂ}
    {U K : Set ℂ} (ho : IsOpen U) (hk : IsCompact K) (hs : K ⊆ U)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4) (D : ℂ)
    (h : TendstoLocallyUniformlyOn Q (profile D f) l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U)
    (V : {w : ℂ // w ∈ K ∧ profile D f w = 0} → Set ℂ)
    (hv : ∀ j, V j ∈ 𝓝 j.val) (hsub : ∀ j, V j ⊆ K)
    (hsep : ∀ j k, ∀ w ∈ V j, w ∈ V k → j = k) :
    ∀ᶠ i in l, (∀ j, ∃ y ∈ V j, Q i y = 0 ∧ deriv (Q i) y ≠ 0 ∧
      ∀ w ∈ V j, Q i w = 0 → w = y) ∧ (∀ w ∈ K, Q i w = 0 → ∃ j, w ∈ V j) := by
  let := (profile_finite hf h0 D hk).to_subtype
  have hp : Differentiable ℂ (profile D f) := by unfold profile; fun_prop
  exact fixed_disc ho h hd hp.differentiableOn hk hs Subtype.val V hv hsub hsep
    (fun j => ⟨j.property.2, profile_simple hf h0 ode j.property.2⟩)
    (fun w hw fw => ⟨⟨w,hw,fw⟩,rfl⟩)

/-- The existence of one limit zero suffices for the limiting minimum.
The approximating zeros need only be chosen on a high probability event. -/
theorem quartic_nearest {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {Q : (Σ n, Ω n) → ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4) (D : ℂ)
    (h : TendstoLocallyUniformlyOn Q (profile D f) (highProbability P) U)
    (hd : ∀ᶠ i in highProbability P, DifferentiableOn ℂ (Q i) U)
    {a : ℂ} (ha : profile D f a = 0) (hu : Metric.closedBall (0:ℂ) ‖a‖ ⊆ U)
    (w : (Σ n, Ω n) → ℂ)
    (hw : ∀ᶠ i in highProbability P, Q i (w i) = 0 ∧ ∀ y, Q i y = 0 → ‖w i‖ ≤ ‖y‖) :
    ∃ z, profile D f z = 0 ∧ 0 < ‖z‖ ∧ (∀ y, profile D f y = 0 → ‖z‖ ≤ ‖y‖) ∧
      Tendsto (fun i => ‖w i‖) (highProbability P) (𝓝 ‖z‖) := by
  have hp : Differentiable ℂ (profile D f) := by unfold profile; fun_prop
  have hk := (isCompact_closedBall (0:ℂ) ‖a‖).inter_right
    (isClosed_eq hp.continuous (continuous_const (y := (0:ℂ))))
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := hk.exists_isMinOn
    ⟨a,by simp [Metric.mem_closedBall],ha⟩ continuous_norm.continuousOn
  have hza : ‖z‖ ≤ ‖a‖ := by simpa [Metric.mem_closedBall] using hz
  have hmin (y : ℂ) (hy : profile D f y = 0) : ‖z‖ ≤ ‖y‖ := by
    rcases le_total ‖y‖ ‖a‖ with hle | hge
    · exact hm (show y ∈ _ from ⟨by simpa [Metric.mem_closedBall] using hle,hy⟩)
    · exact hza.trans hge
  have hn : z ≠ 0 := by
    change profile D f z = 0 at hz'
    rintro rfl
    simp [profile,h0] at hz'
  exact ⟨z,hz',norm_pos_iff.mpr hn,hmin,nearest_limit ho h hd hp.differentiableOn
    ((Metric.closedBall_subset_closedBall hza).trans hu) hz'
    (profile_simple hf h0 ode hz') hmin w hw⟩

private theorem profile_step {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (D : ℂ) (n : ℕ) :
    jet (n+1) (profile D f) = -2*D * ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℂ) * (↑(Nat.descFactorial 1 i) * (0:ℂ)^(1-i)) *
        jet (n-i) (profile D (deriv f)) := by
  let p := fun w : ℂ => -D*w^2
  have hp : AnalyticAt ℂ p 0 := by unfold p; fun_prop
  have h0 : p 0 = 0 := by simp [p]
  have ha : AnalyticAt ℂ (profile D (deriv f)) 0 :=
    (show AnalyticAt ℂ (deriv f) (p 0) by rw [h0]; exact hf.deriv).comp hp
  have he : deriv (profile D f) =ᶠ[𝓝 0] fun w =>
      (-2*D) * (((fun z : ℂ => z^1) * profile D (deriv f)) w) := by
    have ht := hp.continuousAt.tendsto
    rw [h0] at ht
    filter_upwards [ht.eventually hf.eventually_analyticAt] with w hw
    have h : HasDerivAt (profile D f) (deriv f (p w) * (-D * (2 * w))) w := by
      have h' : HasDerivAt p (-D * (2*w)) w := by
        simpa [p] using ((hasDerivAt_id' w).pow 2).const_mul (-D)
      exact hw.differentiableAt.hasDerivAt.comp w h'
    rw [h.deriv, Pi.mul_apply]
    simp only [profile,p,pow_one]; ring
  unfold jet
  rw [iteratedDeriv_succ', (he.iteratedDeriv n).eq_of_nhds,
    iteratedDeriv_const_mul_field, iteratedDeriv_mul (by fun_prop) ha.contDiffAt]
  simp only [iteratedDeriv_pow]

theorem quartic_jets {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (ode : deriv (deriv f) =ᶠ[𝓝 0] fun z => (2*z*deriv f z + f z)/4) (D : ℂ) :
    jet 2 (profile D f) = -2*D*deriv f 0 ∧
    jet 4 (profile D f) = 3*D^2 ∧
    jet 6 (profile D f) = -90*D^3*deriv f 0 := by
  have h₂ : deriv (deriv f) 0 = 1/4 := by rw [ode.eq_of_nhds,h0]; ring
  have h₃ : deriv (deriv (deriv f)) 0 = 3/4 * deriv f 0 := by
    have hd := ((((hasDerivAt_id' (0:ℂ)).const_mul 2).mul
      hf.deriv.differentiableAt.hasDerivAt).add hf.differentiableAt.hasDerivAt).div_const 4
    simp only [Pi.add_apply, Pi.mul_apply] at hd
    rw [ode.deriv_eq, hd.deriv]; ring
  have step {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
      jet 2 (profile D g) = -2*D*deriv g 0 ∧
      jet 4 (profile D g) = -2*D*3*jet 2 (profile D (deriv g)) ∧
      jet 6 (profile D g) = -2*D*5*jet 4 (profile D (deriv g)) := by
    have a := profile_step hg D 1
    have b := profile_step hg D 3
    have c := profile_step hg D 5
    norm_num [Finset.sum_range_succ, Nat.choose, Nat.descFactorial] at a b c
    rw [a,b,c]
    rw [show jet 0 (profile D (deriv g)) = deriv g 0 by simp [jet, profile]]
    exact ⟨by ring,by ring,by ring⟩
  rw [(step hf).1, (step hf).2.1, (step hf).2.2, (step hf.deriv).1,
    (step hf.deriv).2.1, (step hf.deriv.deriv).1, h₂, h₃]
  exact ⟨rfl,by ring,by ring⟩

theorem response_in_probability {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {U : Set ℂ} (ho : IsOpen U) (hz : 0 ∈ U) {Q L : (Σ n, Ω n) → ℂ → ℂ}
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (ode : deriv (deriv f) =ᶠ[𝓝 0] fun z => (2*z*deriv f z + f z)/4) (D : ℂ)
    (h : TendstoLocallyUniformlyOn Q (profile D f) (highProbability P) U)
    (hd : ∀ᶠ i in highProbability P, DifferentiableOn ℂ (Q i) U)
    (hg : ∀ᶠ i in highProbability P, LogGerm (Q i) (L i)) :
    Tendsto (fun i => jet 2 (L i)) (highProbability P) (𝓝 (-2*D*deriv f 0)) ∧
    Tendsto (fun i => jet 4 (L i)) (highProbability P) (𝓝 (12*D^2*(1/4-deriv f 0^2))) ∧
    Tendsto (fun i => jet 6 (L i)) (highProbability P) (𝓝 (-240*D^3*deriv f 0^3)) := by
  obtain ⟨a,b,c⟩ := quartic_jets hf h0 ode D
  exact response_limit ho hz h hd hg D (deriv f 0) a b c

/-- `p` is the centred pressure difference, `b=N^(-1/4)` in the paper.
Only the exponential identity near zero is required. -/
theorem pressure_response {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {U : Set ℂ} (ho : IsOpen U) (hz : 0 ∈ U) {Q p : (Σ n, Ω n) → ℂ → ℂ}
    (N b : (Σ n, Ω n) → ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1)
    (ode : deriv (deriv f) =ᶠ[𝓝 0] fun z => (2*z*deriv f z + f z)/4) (D : ℂ)
    (h : TendstoLocallyUniformlyOn Q (profile D f) (highProbability P) U)
    (hd : ∀ᶠ i in highProbability P, DifferentiableOn ℂ (Q i) U)
    (hp : ∀ᶠ i in highProbability P, AnalyticAt ℂ (p i) 0 ∧ Q i 0 = 1 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), Q i w = Q i (-w)) ∧
      Q i =ᶠ[𝓝 0] fun w => Complex.exp (N i * p i (b i*w))) :
    Tendsto (fun i => N i*b i^2*jet 2 (p i)) (highProbability P) (𝓝 (-2*D*deriv f 0)) ∧
    Tendsto (fun i => N i*b i^4*jet 4 (p i)) (highProbability P)
      (𝓝 (12*D^2*(1/4-deriv f 0^2))) ∧
    Tendsto (fun i => N i*b i^6*jet 6 (p i)) (highProbability P)
      (𝓝 (-240*D^3*deriv f 0^3)) := by
  let L := fun i (w : ℂ) => N i * p i (b i*w)
  have hg : ∀ᶠ i in highProbability P, LogGerm (Q i) (L i) := by
    filter_upwards [hp,hd] with i hi hi'
    have ha : AnalyticAt ℂ (p i) (b i*0) := by simpa using hi.1
    exact logGerm_of_even hi.2.1 (hi'.analyticOnNhd ho 0 hz)
      (analyticAt_const.mul (ha.comp (show AnalyticAt ℂ (fun w => b i*w) 0 by fun_prop)))
      hi.2.2.1 hi.2.2.2
  obtain ⟨a,c,e⟩ := response_in_probability P ho hz hf h0 ode D h hd hg
  have eq (k : ℕ) : (fun i => jet k (L i)) =ᶠ[highProbability P]
      fun i => N i*b i^k*jet k (p i) := by
    filter_upwards [hp] with i hi
    exact scaled_jet hi.1 EventuallyEq.rfl k
  exact ⟨a.congr' (eq 2), c.congr' (eq 4), e.congr' (eq 6)⟩

end IsingGraphCovers.PaperV
