module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Deterministic core of the two-logarithm coexistence law.
After subtracting the constant and dividing by α > 0, take D = 1 + β/α.
The argument uses the slope of a chord to the right endpoint. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Phase
open Real Set

def gap (D x : ℝ) := log x - D * (x - 1)
def entropy (D x : ℝ) := -(x * log x) + (D - 1) * ((1-x) * log (1-x))
def slope (D x : ℝ) := -(x * log x) / (1-x) + (D-1) * log (1-x)
def objective (D c x : ℝ) := entropy D x + c * x

private theorem gap_deriv {D x : ℝ} (hx : 0 < x) :
    HasDerivAt (gap D) (1 / x - D) x := by
  have hd := (hasDerivAt_log hx.ne').sub (((hasDerivAt_id' x).sub_const 1).const_mul D)
  convert hd using 1
  · ext y; simp [gap]
  · simp [one_div]

private theorem gap_inc {D : ℝ} (hD : 1 < D) :
    StrictMonoOn (gap D) (Ioc 0 (1/D)) := by
  have hd : 0 < D := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun x hx => (gap_deriv hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro x hx
    rw [(gap_deriv hx.1).deriv, sub_pos, lt_div_iff₀ hx.1, mul_comm]
    exact (lt_div_iff₀ hd).mp hx.2

private theorem gap_dec {D : ℝ} (hD : 1 < D) :
    StrictAntiOn (gap D) (Icc (1/D) 1) := by
  have hd : 0 < D := by linarith
  have hp := one_div_pos.mpr hd
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x hx => (gap_deriv (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    have hx0 := hp.trans hx.1
    rw [(gap_deriv hx0).deriv, sub_neg, div_lt_iff₀ hx0, mul_comm]
    exact (div_lt_iff₀ hd).mp hx.1

/-- The other solution x = 1 is deliberately excluded. -/
theorem coexistence_root {D : ℝ} (hD : 1 < D) :
    ∃! x, x ∈ Ioo 0 (1/D) ∧ log x = D * (x - 1) := by
  have hd : 0 < D := by linarith
  have h1 : 1/D < 1 := (div_lt_one hd).mpr hD
  have hl : exp (-D) < 1 / D := by
    rw [exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos _) hd).mpr (by linarith [add_one_le_exp D])
  have hleft : gap D (exp (-D)) < 0 := by
    unfold gap
    rw [log_exp]
    nlinarith [mul_pos hd (exp_pos (-D))]
  have hright : 0 < gap D (1/D) := by
    have h := gap_dec hD (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le) h1
    simpa [gap] using h
  obtain ⟨x,hx,he⟩ := intermediate_value_Ioo hl.le
    (f := gap D) (fun y hy => (gap_deriv ((exp_pos _).trans_le hy.1)).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨hleft, hright⟩)
  have xp := (exp_pos _).trans hx.1
  refine ⟨x, ⟨⟨xp,hx.2⟩, sub_eq_zero.mp he⟩, ?_⟩
  rintro y ⟨hy,he'⟩
  exact (gap_inc hD).injOn ⟨hy.1,hy.2.le⟩ ⟨xp,hx.2.le⟩
    ((sub_eq_zero.mpr he').trans he.symm)

private theorem slope_deriv {D x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt (slope D) (-gap D x / (1-x)^2) x := by
  have hm := (sub_pos.mpr h1).ne'
  have d := (hasDerivAt_id' x).const_sub 1
  have hd := ((hasDerivAt_mul_log hx.ne').neg.div d hm).add (d.log hm |>.const_mul (D-1))
  convert hd using 1
  · ext y; simp [slope]
  simp only [gap, Pi.neg_apply]
  field_simp
  ring

private theorem slope_cont {D x : ℝ} (hx : x < 1) :
    ContinuousAt (slope D) x := by
  have h : ContinuousAt (fun y : ℝ => 1 - y) x := continuousAt_const.sub continuousAt_id
  have hn := (sub_pos.mpr hx).ne'
  exact (continuous_mul_log.continuousAt.neg.div h hn).add (continuousAt_const.mul (h.log hn))

/-- Exactly two global maximizers, including the endpoints of the search domain.
No large-deviation principle or asymptotic statement is assumed here. -/
theorem two_maxima {D x : ℝ} (hD : 1 < D) (hx : x ∈ Ioo 0 (1/D))
    (he : log x = D * (x-1)) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    objective D (slope D x) y ≤ objective D (slope D x) 1 ∧
    (objective D (slope D x) y = objective D (slope D x) 1 ↔ y = x ∨ y = 1) := by
  have hd : 0 < D := by linarith
  have h1 : 1/D < 1 := (div_lt_one hd).mpr hD
  have hx1 := hx.2.trans h1
  have gz : gap D x = 0 := sub_eq_zero.mpr he
  have up : StrictMonoOn (slope D) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun z hz => (slope_cont (hz.2.trans_lt hx1)).continuousWithinAt
    · rw [interior_Icc]
      intro z hz
      have l := hz.2.trans hx1
      have hg := gap_inc hD ⟨hz.1,(hz.2.trans hx.2).le⟩ ⟨hx.1,hx.2.le⟩ hz.2
      rw [gz] at hg
      rw [(slope_deriv hz.1 l).deriv]
      exact div_pos (neg_pos.mpr hg) (pow_pos (sub_pos.mpr l) _)
  have down : StrictAntiOn (slope D) (Ico x 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    · exact fun z hz => (slope_cont hz.2).continuousWithinAt
    · rw [interior_Ico]
      intro z hz
      have hz0 := hx.1.trans hz.1
      have hg : 0 < gap D z := by
        rcases le_total z (1/D) with h|h
        · rw [← gz]
          exact gap_inc hD ⟨hx.1,hx.2.le⟩ ⟨hz0,h⟩ hz.1
        · have h' := gap_dec hD ⟨h,hz.2.le⟩ ⟨h1.le,le_rfl⟩ hz.2
          simpa [gap] using h'
      rw [(slope_deriv hz0 hz.2).deriv]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hg) (pow_pos (sub_pos.mpr hz.2) _)
  rcases eq_or_lt_of_le hy.2 with rfl|hy1
  · simp
  have factor : objective D (slope D x) y - objective D (slope D x) 1 =
      (1-y) * (slope D y - slope D x) := by
    simp only [objective, entropy, slope, log_one, sub_self, mul_zero, zero_mul]
    have hn := (sub_pos.mpr hy1).ne'
    have hn' := (sub_pos.mpr hx1).ne'
    field_simp
    ring
  by_cases hxy : y = x
  · rw [hxy, sub_self, mul_zero] at factor
    subst y
    exact ⟨(sub_eq_zero.mp factor).le, iff_of_true (sub_eq_zero.mp factor) (Or.inl rfl)⟩
  have hs : slope D y < slope D x := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact up ⟨hy.1,h.le⟩ ⟨hx.1.le,le_rfl⟩ h
    · exact down ⟨le_rfl,hx1⟩ ⟨h.le,hy1⟩ h
  have hlt := sub_neg.mp (factor.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hy1) (sub_neg.mpr hs)))
  exact ⟨hlt.le, by simp [hlt.ne, hxy, hy1.ne]⟩

/-- Location and equality set in one statement, with the linear coefficient
in the normalization used in the paper. -/
theorem coexistence {D : ℝ} (hD : 1 < D) :
    ∃ x ∈ Ioo 0 (1/D), log x = D * (x-1) ∧
      ∀ y ∈ Icc (0:ℝ) 1,
        let c := D + log x + (D-1) * log (1-x)
        objective D c y ≤ objective D c 1 ∧
        (objective D c y = objective D c 1 ↔ y = x ∨ y = 1) := by
  obtain ⟨x, ⟨hx, he⟩, _⟩ := coexistence_root hD
  have hx1 : x < 1 := hx.2.trans ((div_lt_one (by linarith : 0 < D)).mpr hD)
  have eq : D + log x + (D-1) * log (1-x) = slope D x := by
    rw [slope, he]
    have : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    field_simp
    ring
  refine ⟨x, hx, he, ?_⟩
  intro y hy
  dsimp only
  rw [eq]
  exact two_maxima hD hx he y hy

/-- A whole compact subset of the skipped interval stays uniformly below
one of the two competing values, even when the tilt varies without bound.
This is a variational gap, prior to estimates on the number of wirings. -/
theorem excluded_interval {D x : ℝ} (hD : 1 < D) (hx : x ∈ Ioo 0 (1/D))
    (he : log x = D * (x-1)) {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioo x 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, ∀ y ∈ K,
      objective D c y + δ ≤ max (objective D c x) (objective D c 1) := by
  rcases K.eq_empty_or_nonempty with h | hn
  · exact ⟨1, one_pos, by simp [h]⟩
  let t := slope D x
  have hc : Continuous (objective D t) := by
    have hf : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
    exact (continuous_mul_log.neg.add (continuous_const.mul (continuous_mul_log.comp hf))).add
      (continuous_const.mul continuous_id)
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn hn hc.continuousOn
  obtain ⟨hzx,hz1⟩ := hsub hz
  have hstrict : objective D t z < objective D t 1 := by
    obtain ⟨hle,heq⟩ := two_maxima hD hx he z ⟨(hx.1.trans hzx).le,hz1.le⟩
    exact lt_of_le_of_ne hle (fun h => (heq.mp h).elim hzx.ne' hz1.ne)
  have hx1 := hx.2.trans ((div_lt_one (by linarith : 0 < D)).mpr hD)
  have htie : objective D t x = objective D t 1 :=
    (two_maxima hD hx he x ⟨hx.1.le,hx1.le⟩).2.mpr (.inl rfl)
  refine ⟨_, sub_pos.mpr hstrict, ?_⟩
  intro c y hy
  have hyz : objective D t y ≤ objective D t z := hmax hy
  obtain ⟨hyx,hy1⟩ := hsub hy
  rcases le_total c t with h | h
  · apply le_max_of_le_left
    unfold objective at *
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hyx.le)]
  · apply le_max_of_le_right
    unfold objective at *
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy1.le)]

end IsingGraphCovers.Phase
