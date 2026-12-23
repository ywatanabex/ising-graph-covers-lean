module

public import IsingGraphCovers.Paper05.Quartic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Existence, not asymptotic enumeration, of the zeros needed for Paper V, C(a).
If there were no zeros then the logarithmic derivative would be affine.
This is incompatible with the differential equation. -/
public section
noncomputable section
open Metric Set
namespace IsingGraphCovers.PaperV

private theorem entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hne : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧
      (∀ z, Complex.exp (g z) = f z) ∧ ∀ z, deriv f z = deriv g z * f z := by
  have hd : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  obtain ⟨p,hp⟩ := (hd.div hf hne).isExactOn_univ
  let g (z : ℂ) := p z - p 0
  have hg (z : ℂ) : HasDerivAt g (deriv f z / f z) z :=
    (hp z (mem_univ z)).sub_const (p 0)
  have hg0 : g 0 = 0 := sub_self _
  refine ⟨g,fun z => (hg z).differentiableAt,hg0,?_,fun z => ?_⟩
  · let u (z : ℂ) := f z * Complex.exp (-g z)
    have hu (z : ℂ) : HasDerivAt u 0 z := by
      have h := (hf z).hasDerivAt.mul (hg z).neg.cexp
      convert h using 1
      field_simp [hne z]
      ring
    intro z
    have e := is_const_of_deriv_eq_zero (f := u) (𝕜 := ℂ)
      (fun x => (hu x).differentiableAt) (fun x => (hu x).deriv) z 0
    simp only [u, hg0, h0, Complex.exp_zero, Complex.exp_neg,
      ← div_eq_mul_inv, div_eq_iff (Complex.exp_ne_zero (g z))] at e
    simpa using e.symm
  · rw [(hg z).deriv, div_mul_cancel₀ _ (hne z)]

private theorem third_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : g 0 = 0)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, (g z).re ≤ C * (1 + ‖z‖^2)) (w : ℂ) :
    deriv (deriv (deriv g)) w = 0 := by
  let d := ‖iteratedDeriv 3 g w‖
  suffices d = 0 by
    simpa [d,iteratedDeriv_succ] using this
  by_contra hn
  have hd : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  obtain ⟨R,hR⟩ := exists_gt (max (max 1 ‖w‖) (204*C/d))
  obtain ⟨hR',hbig⟩ := max_lt_iff.mp hR
  obtain ⟨hr,hw⟩ := max_lt_iff.mp hR'
  have hr0 : 0 < R := by linarith
  have hM : 0 < 17*C*R^2 := by positivity
  have hmap : MapsTo g (ball 0 (4*R)) {z | z.re ≤ 17*C*R^2} := by
    intro z hz
    refine (hb z).trans ?_
    have h := mem_ball_zero_iff.mp hz
    have h' : 1+‖z‖^2 ≤ 17*R^2 := by nlinarith [norm_nonneg z]
    linarith [mul_le_mul_of_nonneg_left h' hc.le]
  have hs (z : ℂ) (hz : z ∈ sphere w R) : ‖g z‖ ≤ 34*C*R^2 := by
    have hzw : ‖z-w‖ = R := mem_sphere_iff_norm.mp hz
    have hz' : ‖z‖ ≤ 2*R := by linarith [norm_le_norm_sub_add z w]
    have he := Complex.borelCaratheodory_zero hM hg.differentiableOn hmap
      (by positivity) (mem_ball_zero_iff.mpr (by linarith : ‖z‖ < 4*R)) h0
    refine he.trans ((div_le_iff₀ (by linarith : 0 < 4*R-‖z‖)).mpr ?_)
    linarith [mul_le_mul_of_nonneg_left hz' hM.le]
  have he : d ≤ (3 : ℕ).factorial * (34*C*R^2) / R^3 :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 3 hr0 hg.diffContOnCl hs
  norm_num [Nat.factorial] at he
  have hlt := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hbig) (sq_pos_of_pos hr0)
  linarith [(le_div_iff₀ (pow_pos hr0 3)).mp he]

private theorem affine_derivative {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h3 : ∀ z, deriv (deriv (deriv g)) z = 0) :
    ∃ a b : ℂ, ∀ z, deriv g z = a + b*z := by
  let b := deriv (deriv g) 0
  have h2 (z : ℂ) : deriv (deriv g) z = b :=
    is_const_of_deriv_eq_zero (fun x => (hg.analyticAt x).deriv.deriv.differentiableAt) h3 z 0
  have hd (z : ℂ) : HasDerivAt (fun x => deriv g x - b*x) 0 z := by
    have h := (hg.analyticAt z).deriv.differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul b)
    rw [h2 z, mul_one, sub_self] at h
    exact h
  refine ⟨deriv g 0,b,fun z => ?_⟩
  have h := is_const_of_deriv_eq_zero (𝕜 := ℂ) (f := fun x => deriv g x - b*x)
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) z 0
  simpa [sub_eq_iff_eq_add] using h

theorem quartic_has_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖^2))) :
    ∃ z, f z = 0 := by
  by_contra! hn
  obtain ⟨g,hg,hg0,he,hd⟩ := entire_log hf h0 hn
  have hbound (z : ℂ) : (g z).re ≤ C * (1 + ‖z‖^2) := by
    rw [← Real.exp_le_exp, ← Complex.norm_exp, he]
    exact hb z
  obtain ⟨a,b,hab⟩ := affine_derivative hg (third_zero hg hg0 hc hbound)
  have eq : deriv f = (fun z => a + b*z) * f := by
    funext z
    rw [hd,hab,Pi.mul_apply]
  have ric (z : ℂ) : 4*(b+(a+b*z)^2) - 2*z*(a+b*z) - 1 = 0 := by
    have h' := ode z
    have h := (((hasDerivAt_id' z).const_mul b).const_add a).mul (hf z).hasDerivAt
    rw [eq, h.deriv] at h'
    simp only [eq, Pi.mul_apply] at h'
    apply (mul_eq_zero.mp (show (4*(b+(a+b*z)^2) - 2*z*(a+b*z) - 1)*f z = 0 by
      linear_combination 4*h')).resolve_right (hn z)
  have ha : a * (4*b-1) = 0 := by linear_combination (ric 1 - ric (-1))/4
  have hb' : b * (2*b-1) = 0 := by linear_combination (ric 1 + ric (-1) - 2*ric 0)/4
  have h : 4*b-1 = 0 := by
    rcases mul_eq_zero.mp ha with ha | ha
    · subst a; simpa using ric 0
    · exact ha
  rcases mul_eq_zero.mp hb' with e | e
  · subst b; norm_num at h
  · have : (1:ℂ) = 0 := by linear_combination h - 2*e
    exact one_ne_zero this

theorem profile_has_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖^2)))
    {D : ℂ} (hD : D ≠ 0) : ∃ w, profile D f w = 0 := by
  obtain ⟨z,hz⟩ := quartic_has_zero hf h0 ode hc hb
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (z / -D) (by decide : 0 < 2)
  exact ⟨w, by rw [profile, hw, mul_div_cancel₀ _ (neg_ne_zero.mpr hD), hz]⟩

open Filter Topology

/-- The auxiliary value on the empty zero set is irrelevant: the event
that the infimum is attained is part of the conclusion below. -/
def zeroRadius (f : ℂ → ℂ) : ℝ := sInf {r : ℝ | ∃ z, f z = 0 ∧ ‖z‖ = r}

theorem zeroRadius_congr {f g : ℂ → ℂ} (h : ∀ z, f z = 0 ↔ g z = 0) :
    zeroRadius f = zeroRadius g := by
  simp only [zeroRadius,h]

/-- Only the local zero correspondence is used: the normalizing pressure
need not be continued beyond the first circle. -/
theorem zeroRadius_local {Z Q : ℂ → ℂ} {b : ℂ} (hb : b ≠ 0)
    {a : ℂ} (ha : Q a = 0) (hm : ∀ y, Q y = 0 → ‖a‖ ≤ ‖y‖)
    (he : ∀ y, ‖y‖ ≤ ‖a‖ → (Q y = 0 ↔ Z (b*y) = 0)) :
    zeroRadius Z / ‖b‖ = ‖a‖ := by
  have h : IsLeast {r : ℝ | ∃ z, Z z = 0 ∧ ‖z‖ = r} (‖b‖*‖a‖) := by
    refine ⟨⟨b*a,(he a le_rfl).mp ha,norm_mul _ _⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [mul_comm,← le_div_iff₀ (norm_pos_iff.mpr hb),← norm_div]
    rcases le_total ‖a‖ ‖z/b‖ with hle | hge
    · exact hle
    · exact hm _ ((he _ hge).mpr (by rw [mul_div_cancel₀ _ hb,hz]))
  rw [zeroRadius,h.csInf_eq,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hb)]

theorem nearest_exists {f : ℂ → ℂ} {U : Set ℂ} (ho : IsOpen U)
    (hf : ContinuousOn f U) {a : ℂ} (ha : f a = 0)
    (hu : closedBall (0:ℂ) ‖a‖ ⊆ U) :
    ∃ z, f z = 0 ∧ ‖z‖ = zeroRadius f ∧ ∀ y, f y = 0 → ‖z‖ ≤ ‖y‖ := by
  have hO : IsOpen {z | z ∈ U ∧ f z ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (ho.mem_nhds hz.1) ((hf.continuousAt (ho.mem_nhds hz.1)).eventually_ne hz.2)
  have hk := (isCompact_closedBall (0:ℂ) ‖a‖).diff hO
  obtain ⟨z,hz,hm⟩ := hk.exists_isMinOn ⟨a,by simp [mem_closedBall,ha]⟩
    continuous_norm.continuousOn
  have hz0 : f z = 0 := by
    by_contra hn
    exact hz.2 ⟨hu hz.1,hn⟩
  have hmin (y : ℂ) (hy : f y = 0) : ‖z‖ ≤ ‖y‖ := by
    rcases le_total ‖y‖ ‖a‖ with hle | hge
    · exact hm (show y ∈ _ by simp [mem_closedBall,hle,hy])
    · exact le_trans (by simpa [mem_closedBall] using hz.1) hge
  refine ⟨z,hz0,Eq.symm (IsLeast.csInf_eq ⟨⟨z,hz0,rfl⟩,?_⟩),hmin⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmin y hy

theorem profile_radius_pos {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖^2)))
    {D : ℂ} (hD : D ≠ 0) :
    0 < zeroRadius (profile D f) ∧
      ∃ z, profile D f z = 0 ∧ ‖z‖ = zeroRadius (profile D f) ∧
        ∀ y, profile D f y = 0 → ‖z‖ ≤ ‖y‖ := by
  obtain ⟨w,hw⟩ := profile_has_zero hf h0 ode hc hb hD
  have hp : Continuous (profile D f) :=
    hf.continuous.comp (show Continuous (fun w : ℂ => -D*w^2) by fun_prop)
  obtain ⟨z,hz,he,hm⟩ := nearest_exists isOpen_univ hp.continuousOn hw (subset_univ _)
  have hn : z ≠ 0 := by rintro rfl; simp [profile,h0] at hz
  exact ⟨he ▸ norm_pos_iff.mpr hn,z,hz,he,hm⟩

/-- The field and integral minima are attained. Their relation uses the
two square roots of `-T/D`, not a choice of branch. -/
theorem radius_formula {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖^2)))
    {D : ℂ} (hD : D ≠ 0) :
    zeroRadius (profile D f) = Real.sqrt (zeroRadius f / ‖D‖) := by
  obtain ⟨hp,z,hz,he,hm⟩ := profile_radius_pos hf h0 ode hc hb hD
  have hmin : IsLeast {r : ℝ | ∃ t, f t = 0 ∧ ‖t‖ = r} (‖D‖ * ‖z‖^2) := by
    refine ⟨⟨-D*z^2,hz,by rw [norm_mul,norm_neg,norm_pow]⟩,?_⟩
    rintro r ⟨t,ht,rfl⟩
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (t / -D) (by decide : 0 < 2)
    have hw' : -D*w^2 = t := by rw [hw,mul_div_cancel₀ _ (neg_ne_zero.mpr hD)]
    have hle := hm w (by rw [profile,hw',ht])
    rw [← hw',norm_mul,norm_neg,norm_pow]
    gcongr
  rw [← he,zeroRadius,hmin.csInf_eq,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hD),
    Real.sqrt_sq (norm_nonneg _)]

/-- Local holomorphy on a window strictly containing the first limit circle
suffices. In particular no measurable enumeration of zeros is needed. -/
theorem radius_limit {ι : Type} {l : Filter ι} {Q : ι → ℂ → ℂ} {U : Set ℂ}
    {F : ℂ → ℂ} (ho : IsOpen U) (hf : Differentiable ℂ F)
    (hu : closedBall (0:ℂ) (zeroRadius F) ⊆ U)
    {z : ℂ} (hz : F z = 0) (he : ‖z‖ = zeroRadius F) (ha : deriv F z ≠ 0)
    (hmin : ∀ y, F y = 0 → ‖z‖ ≤ ‖y‖)
    (h : TendstoLocallyUniformlyOn Q F l U) (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U) :
    (∀ᶠ i in l, ∃ w, Q i w = 0 ∧ ‖w‖ = zeroRadius (Q i) ∧
      ∀ y, Q i y = 0 → ‖w‖ ≤ ‖y‖) ∧
      Tendsto (fun i => zeroRadius (Q i)) l (𝓝 (zeroRadius F)) := by
  rw [← he] at hu ⊢
  obtain ⟨δ,hδ,hs⟩ := simple_zero ho h hd hf.differentiableOn
    (hu (by simp [mem_closedBall])) hz ha
  obtain ⟨ε,hε,hsub⟩ := (isCompact_closedBall (0:ℂ) ‖z‖).exists_cthickening_subset_open ho hu
  have hroot : ∀ᶠ i in l, ∃ w, Q i w = 0 ∧ ‖w‖ = zeroRadius (Q i) ∧
      ∀ y, Q i y = 0 → ‖w‖ ≤ ‖y‖ := by
    filter_upwards [hd,hs (min δ ε) (lt_min hδ hε) (min_le_left _ _)] with i hi hi'
    obtain ⟨a,ha',fa,_⟩ := hi'
    apply nearest_exists ho hi.continuousOn fa
    rw [cthickening_closedBall hε.le (norm_nonneg z)] at hsub
    have hab : ‖a-z‖ ≤ ε := (mem_closedBall_iff_norm.mp ha').trans (min_le_right _ _)
    exact (closedBall_subset_closedBall (by linarith [norm_le_norm_sub_add a z])).trans hsub
  refine ⟨hroot,?_⟩
  have sel (i : ι) : ∃ w, (∃ x, Q i x = 0 ∧ ‖x‖ = zeroRadius (Q i) ∧
      ∀ y, Q i y = 0 → ‖x‖ ≤ ‖y‖) →
      Q i w = 0 ∧ ‖w‖ = zeroRadius (Q i) ∧ ∀ y, Q i y = 0 → ‖w‖ ≤ ‖y‖ := by
    by_cases hx : ∃ x, Q i x = 0 ∧ ‖x‖ = zeroRadius (Q i) ∧ ∀ y, Q i y = 0 → ‖x‖ ≤ ‖y‖
    · exact ⟨hx.choose, fun _ => hx.choose_spec⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose w hw using sel
  exact (nearest_limit ho h hd hf.differentiableOn hu hz ha hmin w
    (hroot.mono fun i hi => ⟨(hw i hi).1,(hw i hi).2.2⟩)).congr'
      (hroot.mono fun i hi => (hw i hi).2.1)

theorem scaled_radius_limit {ι : Type} {l : Filter ι} {Q Z : ι → ℂ → ℂ}
    {b : ι → ℂ} {U : Set ℂ} (ho : IsOpen U)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (ode : ∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖^2)))
    {D : ℂ} (hD : D ≠ 0) (hu : closedBall (0:ℂ) (Real.sqrt (zeroRadius f / ‖D‖)) ⊆ U)
    (h : TendstoLocallyUniformlyOn Q (profile D f) l U)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (Q i) U)
    (hz : ∀ᶠ i in l, b i ≠ 0 ∧ ∀ y ∈ U, Q i y = 0 ↔ Z i (b i*y) = 0) :
    Tendsto (fun i => zeroRadius (Z i) / ‖b i‖) l (𝓝 (Real.sqrt (zeroRadius f / ‖D‖))) := by
  rw [← radius_formula hf h0 ode hc hb hD] at hu ⊢
  obtain ⟨hp,z,fz,ez,hm⟩ := profile_radius_pos hf h0 ode hc hb hD
  have hf' : Differentiable ℂ (profile D f) := by unfold profile; fun_prop
  obtain ⟨hr,ht⟩ := radius_limit ho hf' hu fz ez (profile_simple hf h0 ode fz) hm h hd
  obtain ⟨ε,hε,hsub⟩ := (isCompact_closedBall (0:ℂ) _).exists_cthickening_subset_open ho hu
  rw [cthickening_closedBall hε.le hp.le, add_comm ε] at hsub
  apply ht.congr'
  filter_upwards [hr,hz,ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))]
    with i hi hz' hi'
  obtain ⟨w,fw,ew,mw⟩ := hi
  rw [← ew]
  exact (zeroRadius_local hz'.1 fw mw fun y hy => hz'.2 y
    (hsub (mem_closedBall_zero_iff.mpr (hy.trans (ew.le.trans hi'.le))))).symm

/-- Scaling out the nonzero amplitude of the quartic integral preserves
the ODE, quadratic growth of log norm, and the set of zeros. -/
theorem normalize_quartic {F : ℂ → ℂ} (hf : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    (ode : ∀ z, deriv (deriv F) z = (2*z*deriv F z + F z)/4)
    {C : ℝ} (hc : 0 < C) (hb : ∀ z, ‖F z‖ ≤ Real.exp (C * (1 + ‖z‖^2))) :
    let f := fun z => F z / F 0
    Differentiable ℂ f ∧ f 0 = 1 ∧
    (∀ z, deriv (deriv f) z = (2*z*deriv f z + f z)/4) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ z, ‖f z‖ ≤ Real.exp (B * (1 + ‖z‖^2))) ∧
    zeroRadius f = zeroRadius F := by
  intro f
  have hd : deriv f = fun z => deriv F z / F 0 :=
    funext fun z => ((hf z).hasDerivAt.div_const _).deriv
  refine ⟨hf.div_const _,div_self h0,?_,?_,zeroRadius_congr fun z => by simp [f,h0]⟩
  · intro z
    rw [hd, ((hf.analyticAt z).deriv.differentiableAt.hasDerivAt.div_const (F 0)).deriv,ode]
    unfold f
    ring
  · let k := ‖F 0‖⁻¹
    have hk : 0 < k := inv_pos.mpr (norm_pos_iff.mpr h0)
    refine ⟨C+k,by positivity,fun z => ?_⟩
    calc
      ‖f z‖ = ‖F z‖ * k := by unfold f k; rw [norm_div,div_eq_mul_inv]
      _ ≤ Real.exp (C * (1 + ‖z‖^2)) * Real.exp k := by
        gcongr
        · exact hb z
        · linarith [Real.add_one_le_exp k]
      _ ≤ Real.exp ((C+k) * (1 + ‖z‖^2)) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        linarith [mul_nonneg hk.le (sq_nonneg ‖z‖)]

end IsingGraphCovers.PaperV
