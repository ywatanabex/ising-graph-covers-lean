module

public import IsingGraphCovers.Paper05.Integral
public import IsingGraphCovers.Paper05.Existence

/-! Paper V, the concrete limit in C(a) and D. B supplies convergence on
compact subsets; the entire function, its ODE and its zeros are not inputs. -/
public section
noncomputable section
open Filter Topology MeasureTheory Metric
namespace IsingGraphCovers.PaperV

@[expose] def normalized (z : ℂ) := quarticIntegral z / quarticIntegral 0

theorem axes_zero_free (D x : ℝ) :
    profile D normalized x ≠ 0 ∧ profile D normalized (x * Complex.I) ≠ 0 := by
  have hr := quarticIntegral_real_ne (-D*x^2)
  have hi := quarticIntegral_real_ne (D*x^2)
  push_cast at hr hi
  rw [neg_mul] at hr
  unfold profile normalized
  rw [mul_pow,Complex.I_sq]
  simp [hr,hi,quarticIntegral_zero_ne]

theorem normalized_spec :
    Differentiable ℂ normalized ∧ normalized 0 = 1 ∧
    (∀ z, deriv (deriv normalized) z = (2*z*deriv normalized z + normalized z)/4) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ z, ‖normalized z‖ ≤ Real.exp (C * (1 + ‖z‖^2))) ∧
    zeroRadius normalized = zeroRadius quarticIntegral := by
  obtain ⟨C,hc,hb⟩ := quarticIntegral_growth
  exact normalize_quartic quarticIntegral_differentiable quarticIntegral_zero_ne
    quarticIntegral_ode hc hb

theorem integral_has_simple_zero :
    ∃ z, quarticIntegral z = 0 ∧ deriv quarticIntegral z ≠ 0 ∧
      ‖z‖ = zeroRadius quarticIntegral ∧ 0 < ‖z‖ := by
  obtain ⟨hf,h0,ode,⟨_,hc,hb⟩,hr⟩ := normalized_spec
  obtain ⟨w,hw⟩ := quartic_has_zero hf h0 ode hc hb
  obtain ⟨z,hz',he,_⟩ := nearest_exists isOpen_univ hf.continuous.continuousOn hw
    (Set.subset_univ _)
  have hn : z ≠ 0 := by rintro rfl; exact one_ne_zero (h0.symm.trans hz')
  have hs := quartic_simple hf h0 ode hz'
  have hd : deriv normalized z = deriv quarticIntegral z / quarticIntegral 0 :=
    ((quarticIntegral_differentiable z).hasDerivAt.div_const _).deriv
  rw [hd] at hs
  exact ⟨z,by simpa [normalized,quarticIntegral_zero_ne] using hz',
    fun h => hs (by rw [h,zero_div]),he.trans hr,norm_pos_iff.mpr hn⟩

theorem first_circle {D : ℂ} (hD : D ≠ 0) :
    0 < zeroRadius (profile D normalized) ∧
    zeroRadius (profile D normalized) = Real.sqrt (zeroRadius quarticIntegral / ‖D‖) ∧
    ∃ w, profile D normalized w = 0 ∧ deriv (profile D normalized) w ≠ 0 ∧
      ‖w‖ = zeroRadius (profile D normalized) := by
  obtain ⟨hf,h0,ode,⟨_,hc,hb⟩,hr⟩ := normalized_spec
  obtain ⟨hp,w,hw,he,_⟩ := profile_radius_pos hf h0 ode hc hb hD
  exact ⟨hp,by rw [radius_formula hf h0 ode hc hb hD,hr],
    w,hw,profile_simple hf h0 ode hw,he⟩

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  (P : ∀ n, Measure (Ω n))
  {U : Set ℂ} {Q : (Σ n, Ω n) → ℂ → ℂ}

/-- In the paper `b = N^(-1/4)` and `Q` differs from `Z(b·)` by a
nonvanishing analytic factor on the window. -/
theorem first_radius_in_probability {Z : (Σ n, Ω n) → ℂ → ℂ} {b : (Σ n, Ω n) → ℂ}
    (ho : IsOpen U) {D : ℂ} (hD : D ≠ 0)
    (hu : closedBall (0:ℂ) (Real.sqrt (zeroRadius quarticIntegral / ‖D‖)) ⊆ U)
    (h : TendstoLocallyUniformlyOn Q (profile D normalized) (highProbability P) U)
    (hd : ∀ᶠ i in highProbability P, DifferentiableOn ℂ (Q i) U)
    (hz : ∀ᶠ i in highProbability P, b i ≠ 0 ∧ ∀ y ∈ U, Q i y = 0 ↔ Z i (b i*y) = 0) :
    Tendsto (fun i => zeroRadius (Z i) / ‖b i‖) (highProbability P)
      (𝓝 (Real.sqrt (zeroRadius quarticIntegral / ‖D‖))) := by
  obtain ⟨hf,h0,ode,⟨_,hc,hb⟩,hr⟩ := normalized_spec
  rw [← hr] at hu ⊢
  exact scaled_radius_limit ho hf h0 ode hc hb hD hu h hd hz

theorem integral_pressure_response [∀ n, IsProbabilityMeasure (P n)] (ho : IsOpen U) (hz : 0 ∈ U)
    {p : (Σ n, Ω n) → ℂ → ℂ} (N b : (Σ n, Ω n) → ℂ) (D : ℂ)
    (h : TendstoLocallyUniformlyOn Q (profile D normalized) (highProbability P) U)
    (hd : ∀ᶠ i in highProbability P, DifferentiableOn ℂ (Q i) U)
    (hp : ∀ᶠ i in highProbability P, AnalyticAt ℂ (p i) 0 ∧ Q i 0 = 1 ∧
      (∀ᶠ w in 𝓝 (0:ℂ), Q i w = Q i (-w)) ∧
      Q i =ᶠ[𝓝 0] fun w => Complex.exp (N i * p i (b i*w))) :
    let μ := deriv quarticIntegral 0 / quarticIntegral 0
    Tendsto (fun i => N i*b i^2*jet 2 (p i)) (highProbability P) (𝓝 (-2*D*μ)) ∧
    Tendsto (fun i => N i*b i^4*jet 4 (p i)) (highProbability P) (𝓝 (12*D^2*(1/4-μ^2))) ∧
    Tendsto (fun i => N i*b i^6*jet 6 (p i)) (highProbability P) (𝓝 (-240*D^3*μ^3)) := by
  obtain ⟨hf,h0,ode,_⟩ := normalized_spec
  have he : deriv normalized 0 = deriv quarticIntegral 0 / quarticIntegral 0 :=
    ((quarticIntegral_differentiable 0).hasDerivAt.div_const _).deriv
  simpa only [he] using pressure_response P ho hz N b (hf.analyticAt 0) h0
    (Eventually.of_forall ode) D h hd hp

end IsingGraphCovers.PaperV
