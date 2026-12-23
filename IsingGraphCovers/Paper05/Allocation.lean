module

public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt

/-! Paper V, Example 6.9. K₆ □ K₂, s = ξ, x = 5t. -/
public section
noncomputable section
open Filter Topology Set
namespace IsingGraphCovers.PaperV.Switch

theorem allocation {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    0 < (1+z)/36 ∧ 0 < (1-z)/36 ∧
    15*((1+z)/36) + 15*((1-z)/36) + 6*(1/36) = 1 := by
  obtain ⟨h₁,h₂⟩ := hz
  exact ⟨by linarith, by linarith, by ring⟩

/-- Internal and matching arrivals, normalized to internal + coordinate 1.
`a,b,m` are A₊, A₋ and B. The inequalities select the positive branch. -/
theorem four_types {a b m t : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (ht : 0 < t) (hp : 0 < 1-4*a*t) :
    (∃ v p q : ℝ, 0 < v ∧ 0 < p ∧ 0 < q ∧
      1 = t*(4*a+m*q) ∧ v = t*(4*b*v+m*p) ∧ p = 5*t*a ∧ q = 5*t*b*v) ↔
    (1-4*a*t)*(1-4*b*t) - 25*a*b*m^2*t^4 = 0 := by
  constructor
  · rintro ⟨v,p,q,_,_,_,h₁,h₂,rfl,rfl⟩
    linear_combination (1-4*b*t)*h₁ + 5*m*b*t^2*h₂
  · intro h
    let v := (1-4*a*t)/(5*m*b*t^2)
    have hv : 0 < v := by unfold v; positivity
    refine ⟨v,5*t*a,5*t*b*v,hv,by positivity,by positivity,?_,?_,rfl,rfl⟩
    · unfold v; field_simp; ring
    · unfold v; field_simp; linear_combination h

@[expose] def A (s z : ℝ) := 1-(1+z)*s

/-- 25 times the left hand side of the four-type equation. -/
def P (s z x : ℝ) :=
  (5-4*A s z*x)*(5-4*A s (-z)*x) - A s z*A s (-z)*(1-s)^2*x^4

theorem normalization (s z t : ℝ) :
    P s z (5*t) = 25*((1-4*A s z*t)*(1-4*A s (-z)*t) -
      25*A s z*A s (-z)*(1-s)^2*t^4) := by unfold P; ring

def quotient (s z : ℝ) :=
  12 + 10*s^2 + 4*s^4 - s^6 - (15+2*s^2-s^4)*(1+s)^2*z^2

theorem linear_residual (s z : ℝ) : P s z (1+s) = s^2 * quotient s z := by
  unfold P A quotient; ring

def fixed := 2 / Real.sqrt 5

theorem fixed_spec : fixed ∈ Ioo (0 : ℝ) 1 ∧ fixed^2 = 4/5 := by
  have h : fixed^2 = 4/5 := by
    unfold fixed; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : 0 < fixed := by unfold fixed; positivity
  exact ⟨⟨hp,by nlinarith⟩,h⟩

def cubicFactor (s : ℝ) :=
  10*s + 4*s^3 - s^5 - 4/5*(30+17*s+4*s^2+s^3-2*s^4-s^5)

theorem cancellation (s : ℝ) : P s fixed (1+s) = s^3 * cubicFactor s := by
  rw [linear_residual, quotient, fixed_spec.2]
  unfold cubicFactor; ring

/-- Continuous proportions: an exact centre for every sufficiently small s.
The extension after division also makes sense at s=0. -/
theorem tuned : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ z ∈ Ioo (0 : ℝ) 1, P s z (1+s) = 0 := by
  have hc (z : ℝ) : Continuous (fun s => quotient s z) := by unfold quotient; fun_prop
  filter_upwards [(hc 0).continuousAt.eventually (lt_mem_nhds
    (show 0 < quotient 0 0 by norm_num [quotient])),
    (hc 1).continuousAt.eventually (gt_mem_nhds
    (show quotient 0 1 < 0 by norm_num [quotient]))] with s h₀ h₁
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' (f := quotient s) zero_le_one
    (by unfold quotient; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨h₁.le,h₀.le⟩)
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,by rw [linear_residual,he,mul_zero]⟩
  · rintro rfl; exact h₀.ne' he
  · rintro rfl; exact h₁.ne he

def slope (s z x y : ℝ) :=
  -40*(1-s) + A s z*A s (-z)*(x+y)*(16-(1-s)^2*(x^2+y^2))

theorem secant (s z x y : ℝ) : P s z x - P s z y = (x-y)*slope s z x y := by
  unfold P slope A; ring

/-- A root on the positive branch exists for small positive densities.
At the endpoints 1 and 1+2s the residuals divided by s tend to 12 and -12. -/
theorem fixed_bracket : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ Icc (1:ℝ) (1+2*s), P s fixed x = 0 := by
  have cl : Continuous (fun s => s^2*cubicFactor s - slope s fixed 1 (1+s)) := by
    unfold cubicFactor slope A; fun_prop
  have cr : Continuous (fun s => s^2*cubicFactor s + slope s fixed (1+2*s) (1+s)) := by
    unfold cubicFactor slope A; fun_prop
  have hl := cl.continuousAt.continuousWithinAt (s := Ioi 0) |>.eventually
    (lt_mem_nhds (show 0 < (0:ℝ)^2*cubicFactor 0 - slope 0 fixed 1 (1+0) by norm_num [slope,A]))
  have hr := cr.continuousAt.continuousWithinAt (s := Ioi 0) |>.eventually
    (gt_mem_nhds (show (0:ℝ)^2*cubicFactor 0 + slope 0 fixed (1+2*0) (1+0) < 0 by
      norm_num [slope,A]))
  filter_upwards [hl,hr,self_mem_nhdsWithin] with s h₁ h₂ hs
  change 0 < s at hs
  have l := secant s fixed 1 (1+s)
  have r := secant s fixed (1+2*s) (1+s)
  rw [cancellation] at l r
  have hleft : 0 ≤ P s fixed 1 := by
    linarith [mul_pos hs h₁]
  have hright : P s fixed (1+2*s) ≤ 0 := by
    linarith [mul_neg_of_pos_of_neg hs h₂]
  exact intermediate_value_Icc' (f := P s fixed) (by linarith : (1:ℝ) ≤ 1+2*s)
    (by unfold P; fun_prop) (show (0:ℝ) ∈ Icc _ _ from ⟨hright,hleft⟩)

/-- A single selection works along all sequences s → 0⁺. -/
theorem fixed_branch : ∃ t : ℝ → ℝ, Tendsto t (𝓝[>] 0) (𝓝 (1/5)) ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), P s fixed (5*t s) = 0 ∧
      0 < t s ∧ 0 < 1-4*A s fixed*t s := by
  classical
  let good (s : ℝ) := ∃ x ∈ Icc (1:ℝ) (1+2*s), P s fixed x = 0
  let x (s : ℝ) := if h : good s then h.choose else 1
  have hx : ∀ᶠ s in 𝓝[>] (0:ℝ), x s ∈ Icc (1:ℝ) (1+2*s) ∧ P s fixed (x s) = 0 := by
    filter_upwards [fixed_bracket] with s hs
    simpa only [x,dite_eq_left (show good s from hs)] using hs.choose_spec
  have ht : Tendsto x (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
      (hx.mono fun _ h => h.1.1) (hx.mono fun _ h => h.1.2)
    have c : Continuous (fun s : ℝ => 1+2*s) := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht' := ht.div_const 5
  have hp : Tendsto (fun s => 1-4*A s fixed*(x s/5)) (𝓝[>] 0) (𝓝 (1-4*1*(1/5))) := by
    have hA : Tendsto (fun s => A s fixed) (𝓝[>] 0) (𝓝 1) := by
      have c : Continuous (fun s => A s fixed) := by unfold A; fun_prop
      have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show A 0 fixed = 1 by simp [A]] at h
    exact tendsto_const_nhds.sub ((hA.const_mul 4).mul ht')
  refine ⟨fun s => x s / 5,ht',?_⟩
  filter_upwards [hx,hp.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1-4*1*(1/5)))]
    with s hs hs'
  exact ⟨by rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]; exact hs.2,
    by linarith [hs.1.1],hs'⟩

/-- Every root branch through t=1/5 has nonzero cubic correction -2/5. -/
theorem cubic_limit {ι : Type} {l : Filter ι} {s t : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 (1/5)))
    (hne : ∀ᶠ i in l, s i ≠ 0) (he : ∀ᶠ i in l, P (s i) fixed (5*t i) = 0) :
    Tendsto (fun i => (t i - (1+s i)/5) / (s i)^3) l (𝓝 (-2/5)) := by
  have hc : Continuous (fun p : ℝ × ℝ => slope p.1 fixed (5*p.2) (1+p.1)) := by
    unfold slope A; fun_prop
  have hd : Tendsto (fun i => slope (s i) fixed (5*t i) (1+s i)) l (𝓝 (-12)) := by
    have h := (hc.tendsto (0,1/5)).comp (hs.prodMk_nhds ht)
    norm_num [Function.comp_def, slope, A] at h ⊢
    exact h
  have hn : Tendsto (fun i => -cubicFactor (s i)/5) l (𝓝 (24/5)) := by
    have c : Continuous (fun a => -cubicFactor a/5) := by unfold cubicFactor; fun_prop
    have h := (c.tendsto 0).comp hs
    norm_num [Function.comp_def, cubicFactor] at h ⊢
    exact h
  have H := hn.div hd (by norm_num)
  rw [show (24/5 : ℝ)/(-12) = -2/5 by norm_num] at H
  apply H.congr'
  filter_upwards [hne, he, hd.eventually_ne (by norm_num : (-12:ℝ) ≠ 0)] with i hi fi di
  apply (div_eq_div_iff di (pow_ne_zero 3 hi)).mpr
  have e := secant (s i) fixed (5*t i) (1+s i)
  rw [fi, cancellation] at e
  linear_combination e / 5

/-- With `scale = √N`, `s = 4r/(3N)`, the right side is precisely the
cube test for `r = o(N^(5/6))`. Any rounding error negligible on this
scale is allowed. -/
theorem window_iff {ι : Type} {l : Filter ι} {s t scale err : ι → ℝ}
    (hs : Tendsto s l (𝓝 0)) (ht : Tendsto t l (𝓝 (1/5)))
    (hne : ∀ᶠ i in l, s i ≠ 0) (he : ∀ᶠ i in l, P (s i) fixed (5*t i) = 0)
    (hr : Tendsto (fun i => scale i * err i) l (𝓝 0)) :
    Tendsto (fun i => scale i * (t i + err i - (1+s i)/5)) l (𝓝 0) ↔
      Tendsto (fun i => scale i * (s i)^3) l (𝓝 0) := by
  have hc := cubic_limit hs ht hne he
  constructor
  · intro h
    have hd := (h.sub hr).div hc (by norm_num)
    rw [sub_zero, zero_div] at hd
    apply hd.congr'
    filter_upwards [hne, hc.eventually_ne (by norm_num : (-2/5:ℝ) ≠ 0)] with i hi hi'
    apply (div_eq_iff hi').mpr
    field_simp
    ring
  · intro h
    have hd := (h.mul hc).add hr
    rw [zero_mul, zero_add] at hd
    apply hd.congr'
    filter_upwards [hne] with i hi
    field_simp
    ring

end IsingGraphCovers.PaperV.Switch
