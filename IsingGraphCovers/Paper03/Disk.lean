module
public import IsingGraphCovers.Paper03.LeeYang

/-! A quadratic disk lemma for the ferromagnetic edge operation. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Disk

private theorem inside (u : ℂ) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → 1-u*z ≠ 0) : ‖u‖ < 1 := by
  by_contra! hu
  have p : 0 < ‖u‖ := by linarith
  apply h u⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hu)
  rw [mul_inv_cancel₀ (norm_pos_iff.mp p),sub_self]

private theorem pair {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : 1-(t:ℂ)*(u+v)+u*v ≠ 0 := by
  have eq : ‖1-(t:ℂ)*u‖^2 - ‖(t:ℂ)-u‖^2 = (1-t^2)*(1-‖u‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have a : ‖(t:ℂ)-u‖ ≤ ‖1-(t:ℂ)*u‖ := by
    have hi : 0 ≤ (1-t^2)*(1-‖u‖^2) :=
      mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg u])
    nlinarith [norm_nonneg ((t:ℂ)-u),norm_nonneg (1-(t:ℂ)*u)]
  have p : 0 < ‖1-(t:ℂ)*u‖ := by
    apply norm_pos_iff.mpr
    intro h
    have q := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at q
    nlinarith [norm_nonneg u]
  intro he
  have hh : (1-(t:ℂ)*u) = ((t:ℂ)-u)*v := by linear_combination he
  have hq := congrArg norm hh
  rw [norm_mul] at hq
  nlinarith [mul_le_mul_of_nonneg_right a (norm_nonneg v)]

/-- For a quadratic nonvanishing on the closed disk, damping the middle
coefficient by any number in [0,1] cannot produce a zero at one. -/
theorem damp (a b c : ℂ) (h : ∀ z : ℂ, ‖z‖ ≤ 1 → a+b*z+c*z^2 ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : a+b*t+c ≠ 0 := by
  have ha : a ≠ 0 := by simpa using h 0 (by simp)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*a*c) (by decide : 0 < 2)
  let u := (-b+d)/(2*a)
  let v := (-b-d)/(2*a)
  have e : -(a*(u+v)) = b := by unfold u v; field_simp; ring
  have g : a*(u*v) = c := by
    unfold u v
    field_simp
    linear_combination -hd
  have f (z : ℂ) : a*(1-u*z)*(1-v*z) = a+b*z+c*z^2 := by
    linear_combination z*e + z^2*g
  have ne (z : ℂ) (hz : ‖z‖ ≤ 1) : a*(1-u*z)*(1-v*z) ≠ 0 := by rw [f]; exact h z hz
  have hu := inside u fun z hz => right_ne_zero_of_mul (left_ne_zero_of_mul (ne z hz))
  have hv := inside v fun z hz => right_ne_zero_of_mul (ne z hz)
  rw [show a+b*t+c = a*(1-(t:ℂ)*(u+v)+u*v) by linear_combination -(t:ℂ)*e - g]
  exact mul_ne_zero ha (pair hu hv ht ht')

end IsingGraphCovers.Disk
