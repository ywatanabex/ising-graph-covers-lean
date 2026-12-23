module

public import IsingGraphCovers.Paper07.Correspondence
public import IsingGraphCovers.Paper07.Contraction
public import IsingGraphCovers.Paper07.Scalar
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Nonsingularity for the cleared and rational BP equations.
A relative variation on a negative edge is measured in the opposite
direction. This restores the same contraction bound as on a positive edge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Finset

variable {V E : Type} (G : Graph V E) [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The cleared ratio equations, only tested at admissible real roots. -/
def residual (a : E → ℝ) (b : V → ℝ) (y : Dart E → ℝ) (d : Dart E) :=
  y d * (cavity G b y d + a d.1) - (a d.1 * cavity G b y d + 1)

theorem residual_differentiable (a : E → ℝ) (b : V → ℝ) :
    Differentiable ℝ (residual G a b) := by
  apply differentiable_pi.mpr
  intro d
  unfold residual cavity
  fun_prop

private theorem line_prod {ι : Type} [DecidableEq ι] (s : Finset ι) (y z : ι → ℝ)
    (hy : ∀ d, y d ≠ 0) :
    HasDerivAt (fun t : ℝ => ∏ d ∈ s, (y d + t * z d))
      ((∏ d ∈ s, y d) * ∑ d ∈ s, z d / y d) 0 := by
  have hp (d : ι) (_ : d ∈ s) : HasDerivAt (fun t : ℝ => y d + t * z d) (z d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (z d)).const_add (y d)
  have h := HasDerivAt.fun_finsetProd hp
  simp only [zero_mul, add_zero, smul_eq_mul] at h
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [← s.mul_prod_erase y hd]
  field_simp [hy d]

private theorem cavity_line (b : V → ℝ) (y z : Dart E → ℝ) (hy : ∀ d, y d ≠ 0) (d : Dart E) :
    HasDerivAt (fun t : ℝ => cavity G b (y + t • z) d)
      (cavity G b y d * ((∑ f ∈ incoming G (tail G d), z f / y f) - z (rev d) / y (rev d))) 0 := by
  let I := incoming G (tail G d)
  have hm : rev d ∈ I := mem_filter.mpr ⟨mem_univ _, rfl⟩
  have he : (univ.filter fun u => head G u = head G (rev d) ∧ u ≠ rev d) = I.erase (rev d) := by
    ext u
    unfold I incoming
    rw [mem_filter, mem_erase, mem_filter]
    simp [tail, and_comm]
  have ht := (line_prod (I.erase (rev d)) y z hy).const_mul (b (tail G d))
  unfold cavity
  rw [he, ← sum_erase_eq_sub hm, mul_assoc]
  exact ht

/-- Logarithmic variations satisfy a scalar equation on each arc. -/
private theorem tangent_eq {a : E → ℝ} {b : V → ℝ} (y : RealRoot G a b)
    (z : Dart E → ℝ) (hz : fderiv ℝ (residual G a b) y.val z = 0) (d : Dart E) :
    let X := cavity G b y.val d
    let A := a d.1
    (A * X + 1) * (X + A) * (z d / y.val d) =
      (A^2 - 1) * X * ((∑ f ∈ incoming G (tail G d), z f / y.val f) - z (rev d) / y.val (rev d)) := by
  have hl : HasDerivAt (fun t : ℝ => y.val + t • z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add y.val
  have hres := ((residual_differentiable G a b).differentiableAt
    (x := y.val + (0:ℝ) • z)).hasFDerivAt.comp_hasDerivAt 0 hl
  simp only [zero_smul, add_zero, hz] at hres
  let pr : (Dart E → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj d
  have hzero : HasDerivAt (fun t : ℝ => residual G a b (y.val + t • z) d) 0 0 := by
    simpa [Function.comp_def, pr] using pr.hasFDerivAt.comp_hasDerivAt 0 hres
  have hd : HasDerivAt (fun t : ℝ => y.val d + t * z d) (z d) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (z d)).const_add (y.val d)
  have hc := cavity_line G b y.val z y.property.nonzero d
  have h := ((hd.fun_mul (hc.add_const (a d.1))).fun_sub
    ((hc.const_mul (a d.1)).add_const 1)).unique hzero
  simp only [zero_smul, add_zero, zero_mul] at h
  dsimp only
  have he := y.property.fixed d
  generalize cavity G b y.val d = X at h he ⊢
  generalize ((∑ f ∈ incoming G (tail G d), z f / y.val f) - z (rev d) / y.val (rev d)) = R at h ⊢
  field_simp [y.property.nonzero d]
  linear_combination y.val d * (X + a d.1) * h - ((X + a d.1) * z d + y.val d * X * R) * he

/-- Relative derivative in the positive branch. -/
private theorem relative_bound {a u x r : ℝ} (ha : 0 < a)
    (ht : (a * Real.exp u + 1) * (Real.exp u + a) * x = (a^2 - 1) * Real.exp u * r) :
    |x| ≤ updateSlope a u * |r| := by
  have he : x = Real.sinh (Real.log a) / (Real.cosh (Real.log a) + Real.cosh u) * r := by
    rw [← mul_div_right_comm, eq_div_iff (add_pos (Real.cosh_pos _) (Real.cosh_pos _)).ne',
      Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg, Real.exp_log ha]
    field_simp
    linear_combination ht
  rw [he, abs_mul, abs_div, abs_of_pos (add_pos (Real.cosh_pos _) (Real.cosh_pos _))]
  exact le_rfl

/-- On a flipped edge the positive cavity ratio is -y. Interchange the
relative variations of the message and cavity before applying the bound. -/
private theorem tangent_flip {a X y x r : ℝ} (hd : X + a ≠ 0)
    (hy : y * (X + a) = a * X + 1)
    (ht : (a * X + 1) * (X + a) * x = (a^2 - 1) * X * r) :
    (a * (-y) + 1) * (-y + a) * r = (a^2 - 1) * (-y) * x := by
  rw [(eq_div_iff hd).mpr hy]
  field_simp
  linear_combination (a^2 - 1) * ht

/-- A tangent vector bounded by the cavity comparison must vanish. Apply
the same contraction theorem to a linear update chosen coordinatewise. -/
private theorem zero_of_bound {S : Finset E} (hs : Eulerian G S)
    {t : E → ℝ} (ht : ∀ e, 0 < t e) (hlt : ∀ e, t e < 1) (hw : Weak G t)
    (z : Dart E → ℝ)
    (hz : ∀ d, |z d| ≤ t d.1 * |fieldLog G 1 S z (tail G d) - z (rev d)|) : z = 0 := by
  let C (x : Dart E → ℝ) (d : Dart E) := fieldLog G 1 S x (tail G d) - x (rev d)
  let k (d : Dart E) := z d / C z d
  have hk (d : Dart E) : |k d| ≤ t d.1 ∧ k d * C z d = z d := by
    have h : |z d| ≤ t d.1 * |C z d| := hz d
    unfold k
    by_cases he : C z d = 0
    · rw [he, abs_zero, mul_zero, abs_nonpos_iff] at h
      simp [h, (ht d.1).le]
    · exact ⟨by rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr he)).mpr h, div_mul_cancel₀ _ he⟩
  let F (x : Dart E → ℝ) (d : Dart E) := k d * C x d
  have hc := unique_of_cavity_bound G 1 hs ht hlt hw F (by
    intro x y d
    unfold F
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hk d).1 (abs_nonneg _))
  apply hc.unique (show F z = z from funext fun d => (hk d).2)
  funext d
  simp [F, C, fieldLog, signed]

private theorem field_variation {S : Finset E} (hs : Eulerian G S)
    (x : Dart E → ℝ) (u : V → ℝ) (hu : ∀ v, u v = ∑ d ∈ incoming G v, x d)
    (z : Dart E → ℝ) (hz : ∀ d, z d = if d.1 ∈ S then u (head G d) - x d else x d) :
    fieldLog G 1 S z = u := by
  funext v
  have he : Even (degreeIn G S v) := by
    simpa [degreeIn, incoming, filter_filter] using hs v
  have hne : 1 - (degreeIn G S v : ℝ) ≠ 0 := by
    obtain ⟨n,hn⟩ := he
    exact sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ degreeIn G S v by omega))
  unfold fieldLog
  rw [div_eq_iff hne, Pi.one_apply, Real.log_one, zero_add]
  have hsum : ∑ d ∈ incoming G v, signed S d (z d) =
      ∑ d ∈ incoming G v, (x d - if d.1 ∈ S then u v else 0) := by
    apply sum_congr rfl
    intro d hd
    rw [hz, signed, (mem_filter.mp hd).2]
    split <;> ring
  rw [hsum, sum_sub_distrib, ← hu, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold degreeIn
  ring

variable [Fintype V]

private theorem kernel_trivial {a : E → ℝ} {b : V → ℝ}
    (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v)
    {t : E → ℝ} (ht : ∀ e, 0 < t e) (hlt : ∀ e, t e < 1) (hw : Weak G t)
    (hslope : ∀ S, Eulerian G S → ∀ l, step G a b S l = l → ∀ d,
      updateSlope (a d.1) (fieldLog G b S l (tail G d) - l (rev d)) ≤ t d.1)
    (y : RealRoot G a b)
    (dy : Dart E → ℝ) (hk : fderiv ℝ (residual G a b) y.val dy = 0) : dy = 0 := by
  let S := sector G a b y
  have hs : Eulerian G S := sector_eulerian G a b hb (signedRoots G ha hb) y
  obtain ⟨l, hl, hrep⟩ := represents G ha hb hs y rfl
  let f := fieldLog G b S l
  have hf : totalField G b y.val = fun v => Real.exp (f v) := by
    rw [← hrep]
    exact (decode_field G hb hs f l).mpr rfl
  let x := fun d => dy d / y.val d
  let u := fun v => ∑ d ∈ incoming G v, x d
  let z := fun d : Dart E => if d.1 ∈ S then u (head G d) - x d else x d
  have hu : fieldLog G 1 S z = u := field_variation G hs x u (fun _ => rfl) z (fun _ => rfl)
  have hz : z = 0 := by
    apply zero_of_bound G hs ht hlt hw
    intro d
    rw [hu]
    let c := f (tail G d) - l (rev d)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hslope S hs l hl d) (abs_nonneg _))
    apply relative_bound (ha d.1)
    change (a d.1 * Real.exp c + 1) * (Real.exp c + a d.1) * z d =
      (a d.1 ^ 2 - 1) * Real.exp c * (u (tail G d) - z (rev d))
    by_cases h : d.1 ∈ S
    · have hY : Real.exp c = -y.val (rev d) := by
        rw [← hrep, show c = f (tail G d) - l (rev d) from rfl, Real.exp_sub]
        simp only [reconstruct, decode, flip, rev_edge, h, ite_true, f, tail, neg_div, neg_neg]
      rw [hY]
      have ht' := tangent_flip (y.property.denom (rev d)) (y.property.fixed (rev d))
        (tangent_eq G y dy hk (rev d))
      simpa only [z, rev_edge, h, ite_true, show head G (rev d) = tail G d from rfl,
        sub_sub_cancel, tail_rev, rev_rev, u, x] using ht'
    · have hY : y.val (rev d) = Real.exp (l (rev d)) := by
        rw [← hrep]
        simp only [reconstruct, decode, flip, rev_edge, h, ite_false]
      have hX : Real.exp c = cavity G b y.val d := by
        rw [show c = f (tail G d) - l (rev d) from rfl, Real.exp_sub, div_eq_iff (Real.exp_ne_zero _), ← hY,
          ← field_factor, hf]
      rw [hX]
      simpa only [z, rev_edge, h, ite_false, u, x] using tangent_eq G y dy hk d
  have hzero (v : V) : u v = 0 := by
    rw [← hu, hz]
    simp [fieldLog, signed]
  funext d
  have hd := congrFun hz d
  simp [z, hzero] at hd
  have hx : x d = 0 := by split at hd <;> simpa using hd
  exact (div_eq_zero_iff.mp hx).resolve_right (y.property.nonzero d)

/-- The Fréchet derivative of the cleared system in the original message
ratios is a bijection. This includes all nonempty sign sectors. -/
theorem jacobian_bijective_of_slope {a : E → ℝ} {b : V → ℝ}
    (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v)
    {t : E → ℝ} (ht : ∀ e, 0 < t e) (hlt : ∀ e, t e < 1) (hw : Weak G t)
    (hslope : ∀ S, Eulerian G S → ∀ l, step G a b S l = l → ∀ d,
      updateSlope (a d.1) (fieldLog G b S l (tail G d) - l (rev d)) ≤ t d.1)
    (y : RealRoot G a b) :
    Function.Bijective (fderiv ℝ (residual G a b) y.val) := by
  have hinj : Function.Injective (fderiv ℝ (residual G a b) y.val) := by
    intro x z hx
    apply sub_eq_zero.mp
    apply kernel_trivial G ha hb ht hlt hw hslope y
    rw [map_sub, hx, sub_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (residual G a b) y.val).toLinearMap)).mp hinj⟩

/-- The weak-coupling case uses the global derivative bound. -/
theorem jacobian_bijective {a : E → ℝ} {b : V → ℝ}
    (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v)
    (ht : ∀ e, 0 < gain (a e)) (hlt : ∀ e, gain (a e) < 1)
    (hw : Weak G (fun e => gain (a e))) (y : RealRoot G a b) :
    Function.Bijective (fderiv ℝ (residual G a b) y.val) :=
  jacobian_bijective_of_slope G ha hb ht hlt hw
    (fun _ _ _ _ d => updateSlope_le_gain (ha d.1) _) y

/-- Identity minus the BP update in the original ratio coordinates. -/
def ratioResidual (a : E → ℝ) (b : V → ℝ) (y : Dart E → ℝ) (d : Dart E) :=
  y d - (a d.1 * cavity G b y d + 1) / (cavity G b y d + a d.1)

omit [Fintype V] in
/-- Clearing denominators at admissible roots cannot mask a singularity. -/
theorem ratio_jacobian_bijective {a : E → ℝ} {b : V → ℝ} (y : RealRoot G a b)
    (hc : Function.Bijective (fderiv ℝ (residual G a b) y.val)) :
    Function.Bijective (fderiv ℝ (ratioResidual G a b) y.val) := by
  let D := fun (x : Dart E → ℝ) (d : Dart E) => cavity G b x d + a d.1
  have hd : DifferentiableAt ℝ D y.val := by
    apply differentiableAt_pi.mpr
    intro d
    unfold D cavity
    fun_prop
  have hr : DifferentiableAt ℝ (ratioResidual G a b) y.val := by
    apply differentiableAt_pi.mpr
    intro d
    have hn : cavity G b y.val d + a d.1 ≠ 0 := y.property.denom d
    unfold ratioResidual
    simp only [div_eq_mul_inv]
    have hi := (differentiableAt_pi.mp hd d).inv hn
    exact DifferentiableAt.sub (f := fun x => x d) (by fun_prop)
      (DifferentiableAt.mul (a := fun x => a d.1 * cavity G b x d + 1)
        (by unfold cavity; fun_prop) hi)
  have hzero : ratioResidual G a b y.val = 0 := by
    exact funext fun d => sub_eq_zero.mpr (rational_fixed G y.property d)
  have he : residual G a b =ᶠ[nhds y.val] (D * ratioResidual G a b) := by
    have hall : ∀ᶠ x in nhds y.val, ∀ d, D x d ≠ 0 := by
      apply Filter.eventually_all.mpr
      intro d
      exact (differentiableAt_pi.mp hd d).continuousAt.eventually_ne (y.property.denom d)
    filter_upwards [hall] with x hx
    funext d
    change x d * D x d - _ = D x d * (x d - _ / D x d)
    rw [mul_sub, mul_div_cancel₀ _ (hx d), mul_comm]
  have he' := ((hd.hasFDerivAt.mul hr.hasFDerivAt).congr_of_eventuallyEq he).fderiv
  rw [hzero, zero_smul, add_zero] at he'
  have hinj : Function.Injective (fderiv ℝ (ratioResidual G a b) y.val) := by
    intro v w h
    apply hc.injective
    rw [he']
    exact congrArg (fun z => D y.val • z) h
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (ratioResidual G a b) y.val).toLinearMap)).mp hinj⟩

end IsingGraphCovers.PaperVII
