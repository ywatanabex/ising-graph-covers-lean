module

public import IsingGraphCovers.Paper01.Coexistence
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic

/-! Selection equation of Paper I, Theorem C (part c).

For a finite family of active connected types with sheet numbers `d i > 0`,
weights `z i > 0` summing to one and `b = r - 1 > 0`, the pressure gap
`L = τ j` solves
`L = ∑ i, z i * (b + 1 / d i) * (1 - exp (-(d i * L)))`.
The file proves that this equation has exactly one positive root, the
comparison chain of Theorem C(c) with its strictness and equality cases, the
balance identity behind the low-pressure fractions `z i * exp (-(d i * L))`,
and the equal-sheet case (Theorem C(b)) through `Phase.coexistence`.
This module formalizes the algebra and calculus of the selection equation.
The variational formula and the probability limits are inputs from the paper. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Selection
open Real Set

/-! ### Two one-variable inequalities -/

/-- `(1 - e^{-s}) / s`, the slope of the chord of `1 - e^{-s}` from `0`. -/
def kernel (s : ℝ) : ℝ := (1 - exp (-s)) / s

theorem kernel_strictAntiOn : StrictAntiOn kernel (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : (0:ℝ) < s := hs
  have ht0 : (0:ℝ) < t := ht
  have h := strictConvexOn_exp.secant_strict_mono (a := 0) (x := -t) (y := -s)
    (mem_univ _) (mem_univ _) (mem_univ _) (by linarith) (by linarith) (by linarith)
  simp only [exp_zero, sub_zero] at h
  have e : ∀ u : ℝ, u ≠ 0 → (exp (-u) - 1) / -u = (1 - exp (-u)) / u := by
    intro u hu
    rw [div_neg, ← neg_div, neg_sub]
  rw [e t ht0.ne', e s hs0.ne'] at h
  exact h

/-- `2v < e^v - e^{-v}` for `v > 0` (that is, `v < sinh v`). -/
theorem two_mul_lt_exp_sub_exp_neg {v : ℝ} (hv : 0 < v) : 2 * v < exp v - exp (-v) := by
  let φ : ℝ → ℝ := fun x => exp x - exp (-x) - 2 * x
  have hder : ∀ x, HasDerivAt φ (exp x + exp (-x) - 2) x := by
    intro x
    have h1 := hasDerivAt_exp x
    have h2 := (hasDerivAt_neg x).exp
    have h3 := (hasDerivAt_id x).const_mul (2:ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : StrictMonoOn φ (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun x _ => (hder x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : (0:ℝ) < x := hx
      rw [(hder x).deriv]
      have a1 := add_one_lt_exp hx0.ne'
      have a2 := add_one_lt_exp (neg_ne_zero.mpr hx0.ne')
      linarith
  have := hmono (show (0:ℝ) ∈ Ici 0 from le_refl 0) (le_of_lt hv) hv
  simp only [φ, exp_zero, neg_zero, mul_zero, sub_self] at this
  linarith

/-- `h(u) = 1/(1 - e^{-u}) - 1/u`. For a fixed point `L` of one branch,
`h(d L) = b / L`; see `branch_root_gauge`. -/
def gauge (u : ℝ) : ℝ := (1 - exp (-u))⁻¹ - u⁻¹

theorem gauge_strictMonoOn : StrictMonoOn gauge (Ioi 0) := by
  have hpos : ∀ u : ℝ, 0 < u → 0 < 1 - exp (-u) := fun u hu => by
    have : exp (-u) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hu)
    linarith
  have hder : ∀ u : ℝ, 0 < u →
      HasDerivAt gauge (-(exp (-u)) / (1 - exp (-u)) ^ 2 + (u ^ 2)⁻¹) u := by
    intro u hu
    have hc : HasDerivAt (fun y => 1 - exp (-y)) (exp (-u)) u := by
      have := ((hasDerivAt_neg u).exp).const_sub 1
      convert this using 1
      simp
    have h1 := hc.inv (hpos u hu).ne'
    have h2 := hasDerivAt_inv hu.ne'
    exact (h1.sub h2).congr_deriv (by ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (hder u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    have hu0 : (0:ℝ) < u := hu
    rw [(hder u hu0).deriv]
    -- u e^{-u/2} < 1 - e^{-u}
    have key := two_mul_lt_exp_sub_exp_neg (half_pos hu0)
    set E := exp (-(u/2)) with hE
    have hEpos : 0 < E := exp_pos _
    have hsplit : exp (-u) = E * E := by rw [hE, ← exp_add]; ring_nf
    have hinv : exp (u/2) * E = 1 := by rw [hE, ← exp_add]; simp
    have h1 : u * E < 1 - exp (-u) := by
      rw [hsplit]
      have : u * E < (exp (u/2) - E) * E := by
        apply mul_lt_mul_of_pos_right _ hEpos
        linarith
      nlinarith
    have hp := hpos u hu0
    have h2 : u ^ 2 * exp (-u) < (1 - exp (-u)) ^ 2 := by
      rw [hsplit]
      rw [hsplit] at h1 hp
      have hl : 0 ≤ u * E := by positivity
      nlinarith [mul_self_lt_mul_self hl h1]
    have hlt : exp (-u) / (1 - exp (-u)) ^ 2 < (u ^ 2)⁻¹ := by
      rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
    rw [neg_div]
    linarith


/-! ### The selection equation -/

/-- One active type with `d` sheets: `f_d(l) = (b + 1/d)(1 - e^{-d l})` (Theorem C(c)). -/
def branch (b d l : ℝ) : ℝ := (b + 1 / d) * (1 - exp (-(d * l)))

/-- Right-hand side of the gap equation: `∑ i, z i (b + 1/d i)(1 - e^{-d i L})`. -/
def selection {ι : Type*} [Fintype ι] (b : ℝ) (z d : ι → ℝ) (l : ℝ) : ℝ :=
  ∑ i, z i * branch b (d i) l

theorem branch_div {b d l : ℝ} (hd : 0 < d) (hl : 0 < l) :
    branch b d l / l = (b * d + 1) * kernel (d * l) := by
  unfold branch kernel
  field_simp

theorem branch_ratio_strictAntiOn {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    StrictAntiOn (fun l => branch b d l / l) (Ioi 0) := by
  intro l hl l' hl' hll'
  have hl0 : (0:ℝ) < l := hl
  have hl0' : (0:ℝ) < l' := hl'
  simp only
  rw [branch_div hd hl0, branch_div hd hl0']
  have hk := kernel_strictAntiOn (show d * l ∈ Ioi 0 from mul_pos hd hl0)
    (show d * l' ∈ Ioi 0 from mul_pos hd hl0') (mul_lt_mul_of_pos_left hll' hd)
  have : 0 < b * d + 1 := by positivity
  exact mul_lt_mul_of_pos_left hk this

theorem selection_ratio_strictAntiOn {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ}
    {z d : ι → ℝ} (hb : 0 ≤ b) (hz : ∀ i, 0 < z i) (hd : ∀ i, 0 < d i) :
    StrictAntiOn (fun l => selection b z d l / l) (Ioi 0) := by
  intro l hl l' hl' hll'
  simp only [selection, Finset.sum_div, mul_div_assoc]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  exact mul_lt_mul_of_pos_left (branch_ratio_strictAntiOn hb (hd i) hl hl' hll') (hz i)

theorem branch_lt {b d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (l : ℝ) :
    branch b d l < b + 1 / d := by
  unfold branch
  have : 0 < b + 1 / d := by positivity
  have := exp_pos (-(d * l))
  nlinarith

/-- `f_d(b) > b`, i.e. `e^s > 1 + s` at `s = b d`. -/
theorem lt_branch_self {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : b < branch b d b := by
  unfold branch
  set s := d * b with hs
  have hs0 : 0 < s := mul_pos hd hb
  have he : s + 1 < exp s := add_one_lt_exp hs0.ne'
  have hm : (s + 1) * exp (-s) < 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos s)]
    exact he
  have eq : (b + 1 / d) * (1 - exp (-s)) - b = (1 - (s + 1) * exp (-s)) / d := by
    rw [hs]
    field_simp
    ring
  have : 0 < (1 - (s + 1) * exp (-s)) / d := div_pos (by linarith) hd
  linarith

theorem continuous_selection {ι : Type*} [Fintype ι] (b : ℝ) (z d : ι → ℝ) :
    Continuous (selection b z d) := by
  unfold selection branch
  fun_prop

/-- the gap equation has exactly one positive root, and it exceeds `b = r - 1`. -/
theorem selection_root {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z d : ι → ℝ}
    (hb : 0 < b) (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1) (hd : ∀ i, 0 < d i) :
    ∃! L, 0 < L ∧ selection b z d L = L := by
  set C := ∑ i, z i * (b + 1 / d i) with hC
  have hCb : C - b = ∑ i, z i / d i := by
    have hb' : ∑ i, z i * b = b := by rw [← Finset.sum_mul, hz1, one_mul]
    calc C - b = ∑ i, z i * (b + 1 / d i) - ∑ i, z i * b := by rw [hb']
      _ = ∑ i, (z i * (b + 1 / d i) - z i * b) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i, z i / d i := Finset.sum_congr rfl fun i _ => by ring
  have hbC : b < C := by
    have : 0 < ∑ i, z i / d i :=
      Finset.sum_pos (fun i _ => div_pos (hz i) (hd i)) Finset.univ_nonempty
    linarith
  have hleft : b < selection b z d b := by
    have : ∑ i, z i * b < selection b z d b :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun i _ => mul_lt_mul_of_pos_left (lt_branch_self hb (hd i)) (hz i)
    rwa [← Finset.sum_mul, hz1, one_mul] at this
  have hright : selection b z d C < C :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ => mul_lt_mul_of_pos_left (branch_lt hb.le (hd i) C) (hz i)
  have hcont : ContinuousOn (fun l => selection b z d l - l) (Icc b C) :=
    ((continuous_selection b z d).sub continuous_id).continuousOn
  obtain ⟨L, hL, hLe⟩ := intermediate_value_Ioo' hbC.le hcont
    (show (0:ℝ) ∈ Ioo (selection b z d C - C) (selection b z d b - b) from
      ⟨by linarith, by linarith⟩)
  have hL0 : 0 < L := hb.trans hL.1
  refine ⟨L, ⟨hL0, by linarith [hLe]⟩, ?_⟩
  rintro L' ⟨hL'0, hL'e⟩
  have hanti := selection_ratio_strictAntiOn hb.le hz hd
  have e1 : selection b z d L / L = 1 := by
    rw [show selection b z d L = L by linarith [hLe]]; exact div_self hL0.ne'
  have e2 : selection b z d L' / L' = 1 := by rw [hL'e]; exact div_self hL'0.ne'
  exact hanti.injOn hL'0 hL0 (e2.trans e1.symm)

/-- Positive roots of the gap equation. -/
def IsRoot {ι : Type*} [Fintype ι] (b : ℝ) (z d : ι → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ selection b z d L = L

/-- Positive fixed points of one branch, `L_d` in the gap bounds. -/
def IsBranchRoot (b d L : ℝ) : Prop := 0 < L ∧ branch b d L = L

/-- Sign of `F(l) - l` on each side of the root (Theorem C(c)). -/
theorem lt_selection_iff {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z d : ι → ℝ}
    (hb : 0 ≤ b) (hz : ∀ i, 0 < z i) (hd : ∀ i, 0 < d i) {L l : ℝ}
    (hL : IsRoot b z d L) (hl : 0 < l) :
    l < selection b z d l ↔ l < L := by
  have hanti := selection_ratio_strictAntiOn hb hz hd
  have e1 : selection b z d L / L = 1 := by rw [hL.2]; exact div_self hL.1.ne'
  rw [← one_lt_div hl, ← e1]
  exact hanti.lt_iff_gt hL.1 hl

theorem selection_lt_iff {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z d : ι → ℝ}
    (hb : 0 ≤ b) (hz : ∀ i, 0 < z i) (hd : ∀ i, 0 < d i) {L l : ℝ}
    (hL : IsRoot b z d L) (hl : 0 < l) :
    selection b z d l < l ↔ L < l := by
  have hanti := selection_ratio_strictAntiOn hb hz hd
  have e1 : selection b z d L / L = 1 := by rw [hL.2]; exact div_self hL.1.ne'
  rw [← div_lt_one hl, ← e1]
  exact hanti.lt_iff_gt hl hL.1

theorem selection_unit (b d l : ℝ) :
    selection b (fun _ : Unit => (1:ℝ)) (fun _ => d) l = branch b d l := by
  simp [selection]

theorem isRoot_unit {b d L : ℝ} :
    IsRoot b (fun _ : Unit => (1:ℝ)) (fun _ => d) L ↔ IsBranchRoot b d L := by
  simp [IsRoot, IsBranchRoot, selection_unit]

theorem branch_root {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : ∃! L, IsBranchRoot b d L := by
  obtain ⟨L, hL, hu⟩ := selection_root (ι := Unit) (z := fun _ => 1) (d := fun _ => d)
    hb (fun _ => one_pos) (by simp) (fun _ => hd)
  refine ⟨L, isRoot_unit.mp hL, fun L' h => hu L' (isRoot_unit.mpr h)⟩

theorem lt_branch_iff {b d L l : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hL : IsBranchRoot b d L)
    (hl : 0 < l) : l < branch b d l ↔ l < L := by
  have := lt_selection_iff (ι := Unit) (z := fun _ => 1) (d := fun _ => d) hb
    (fun _ => one_pos) (fun _ => hd) (isRoot_unit.mpr hL) hl
  rwa [selection_unit] at this

theorem branch_lt_iff {b d L l : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hL : IsBranchRoot b d L)
    (hl : 0 < l) : branch b d l < l ↔ L < l := by
  have := selection_lt_iff (ι := Unit) (z := fun _ => 1) (d := fun _ => d) hb
    (fun _ => one_pos) (fun _ => hd) (isRoot_unit.mpr hL) hl
  rwa [selection_unit] at this

/-- `b < L_d` for every real `d > 0` (the gap bounds, left end). -/
theorem lt_branchRoot {b d L : ℝ} (hb : 0 < b) (hd : 0 < d) (hL : IsBranchRoot b d L) :
    b < L :=
  (lt_branch_iff hb.le hd hL hb).mp (lt_branch_self hb hd)

theorem lt_root {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z d : ι → ℝ}
    (hb : 0 < b) (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1) (hd : ∀ i, 0 < d i) {L : ℝ}
    (hL : IsRoot b z d L) : b < L := by
  refine (lt_selection_iff hb.le hz hd hL hb).mp ?_
  have : ∑ i, z i * b < selection b z d b :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun i _ => mul_lt_mul_of_pos_left (lt_branch_self hb (hd i)) (hz i)
  rwa [← Finset.sum_mul, hz1, one_mul] at this


/-! ### Dependence of `L_d` on the sheet number -/

/-- At a fixed point `L` of the branch with `d` sheets, `h(d L) = b / L`. -/
theorem branchRoot_gauge {b d L : ℝ} (hb : 0 ≤ b) (hd : 0 < d) (hL : IsBranchRoot b d L) :
    gauge (d * L) = b / L := by
  obtain ⟨hL0, he⟩ := hL
  unfold branch at he
  unfold gauge
  set E := exp (-(d * L))
  have hbd : 0 < b * d + 1 := by positivity
  have h1 : 1 - E = L * d / (b * d + 1) := by
    field_simp at he ⊢
    linarith
  rw [h1]
  field_simp
  ring


/-- `d ↦ L_d` is strictly decreasing on `d > 0` (Theorem C(c), last paragraph).
The proof follows `u = d L_d`, which increases with `d`, and `b / L_d = h(u)`. -/
theorem branchRoot_strictAnti {b d d' L L' : ℝ} (hb : 0 < b) (hd : 0 < d) (hdd : d < d')
    (hL : IsBranchRoot b d L) (hL' : IsBranchRoot b d' L') : L' < L := by
  have hd' : 0 < d' := hd.trans hdd
  have hu : 0 < d * L := mul_pos hd hL.1
  have hu' : 0 < d' * L' := mul_pos hd' hL'.1
  have k1 : (b * d + 1) * kernel (d * L) = 1 := by
    rw [← branch_div hd hL.1, hL.2, div_self hL.1.ne']
  have k2 : (b * d' + 1) * kernel (d' * L') = 1 := by
    rw [← branch_div hd' hL'.1, hL'.2, div_self hL'.1.ne']
  have hk : kernel (d' * L') < kernel (d * L) := by
    have p1 : 0 < b * d + 1 := by positivity
    have p2 : b * d + 1 < b * d' + 1 := by nlinarith
    have e1 : kernel (d * L) = 1 / (b * d + 1) := by
      field_simp; linarith
    have e2 : kernel (d' * L') = 1 / (b * d' + 1) := by
      field_simp; linarith
    rw [e1, e2]
    exact one_div_lt_one_div_of_lt p1 p2
  have huu : d * L < d' * L' := by
    by_contra hc
    push Not at hc
    exact absurd (kernel_strictAntiOn.antitoneOn hu' hu hc) (not_le.mpr hk)
  have hg := gauge_strictMonoOn hu hu' huu
  rw [branchRoot_gauge hb.le hd hL, branchRoot_gauge hb.le hd' hL'] at hg
  exact (div_lt_div_iff_of_pos_left hb hL.1 hL'.1).mp hg

/-- `L_d = (b + 1/d)(1 - x_D)` with `D = 1 + b d` and `x_D` the root of
`log x = D (x - 1)` in `(0, 1/D)` used in `Phase.coexistence_root`. -/
theorem branchRoot_iff {b d L : ℝ} (hb : 0 < b) (hd : 0 < d) :
    IsBranchRoot b d L ↔ ∃ x ∈ Ioo 0 (1 / (1 + b * d)),
      log x = (1 + b * d) * (x - 1) ∧ L = (b + 1 / d) * (1 - x) := by
  have hD : 0 < 1 + b * d := by positivity
  constructor
  · rintro ⟨hL0, he⟩
    refine ⟨exp (-(d * L)), ⟨exp_pos _, ?_⟩, ?_, ?_⟩
    · -- u e^{-u} < 1 - e^{-u} at u = d L
      set u := d * L with hu
      have hu0 : 0 < u := mul_pos hd hL0
      have hk : (1 + b * d) * (1 - exp (-u)) = u := by
        unfold branch at he; rw [← hu] at he
        field_simp at he; linarith
      have hlt : u * exp (-u) < 1 - exp (-u) := by
        have h1 := add_one_lt_exp hu0.ne'
        have h2 : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
        have h3 := exp_pos (-u)
        nlinarith
      rw [lt_div_iff₀ hD]
      nlinarith [exp_pos (-u)]
    · rw [log_exp]
      unfold branch at he
      field_simp at he
      nlinarith
    · unfold branch at he; exact he.symm
  · rintro ⟨x, ⟨hx0, hx1⟩, hlog, rfl⟩
    have hxlt : x < 1 := hx1.trans_le (by
      rw [div_le_one hD]; nlinarith)
    have hpos : 0 < (b + 1 / d) * (1 - x) := by
      have : 0 < b + 1 / d := by positivity
      exact mul_pos this (by linarith)
    refine ⟨hpos, ?_⟩
    unfold branch
    congr 1
    have : -(d * ((b + 1 / d) * (1 - x))) = log x := by
      rw [hlog]; field_simp; ring
    rw [this, exp_log hx0]

/-- The one-sheet value `L_1 = r (1 - x_r)` with `r = b + 1`. -/
theorem branchRoot_one {b L : ℝ} (hb : 0 < b) :
    IsBranchRoot b 1 L ↔ ∃ x ∈ Ioo 0 (1 / (b + 1)),
      log x = (b + 1) * (x - 1) ∧ L = (b + 1) * (1 - x) := by
  rw [branchRoot_iff hb one_pos]
  simp only [mul_one, div_one, add_comm (1:ℝ) b]

/-! ### The comparison chain of Theorem C(c) -/

theorem le_branch_of_le {b d d' L' : ℝ} (hb : 0 < b) (hd : 0 < d) (hdd : d ≤ d')
    (hL' : IsBranchRoot b d' L') :
    L' ≤ branch b d L' ∧ (d < d' → L' < branch b d L') := by
  have strict : d < d' → L' < branch b d L' := by
    intro h
    obtain ⟨Ld, hLd, -⟩ := branch_root hb hd
    exact (lt_branch_iff hb.le hd hLd hL'.1).mpr (branchRoot_strictAnti hb hd h hLd hL')
  refine ⟨?_, strict⟩
  rcases eq_or_lt_of_le hdd with h | h
  · subst h; exact hL'.2.ge
  · exact (strict h).le

theorem branch_le_of_le {b d d' L' : ℝ} (hb : 0 < b) (hd' : 0 < d') (hdd : d' ≤ d)
    (hL' : IsBranchRoot b d' L') :
    branch b d L' ≤ L' ∧ (d' < d → branch b d L' < L') := by
  have hd : 0 < d := hd'.trans_le hdd
  have strict : d' < d → branch b d L' < L' := by
    intro h
    obtain ⟨Ld, hLd, -⟩ := branch_root hb hd
    exact (branch_lt_iff hb.le hd hLd hL'.1).mpr (branchRoot_strictAnti hb hd' h hL' hLd)
  refine ⟨?_, strict⟩
  rcases eq_or_lt_of_le hdd with h | h
  · subst h; exact hL'.2.le
  · exact (strict h).le

/-- The root of the gap equation lies between the one-branch roots of the extreme sheet
numbers, strictly when the sheet numbers are not all extreme (the gap bounds). -/
theorem root_between {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z d : ι → ℝ}
    (hb : 0 < b) (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1) (hd : ∀ i, 0 < d i)
    {L : ℝ} (hL : IsRoot b z d L) {dmin dmax Lmin Lmax : ℝ} (hdmin : 0 < dmin)
    (hmin : ∀ i, dmin ≤ d i) (hmax : ∀ i, d i ≤ dmax)
    (hLmin : IsBranchRoot b dmin Lmin) (hLmax : IsBranchRoot b dmax Lmax) :
    Lmax ≤ L ∧ L ≤ Lmin ∧ ((∃ i, d i < dmax) → Lmax < L) ∧
      ((∃ i, dmin < d i) → L < Lmin) := by
  have sum_const : ∀ c : ℝ, ∑ i, z i * c = c := fun c => by
    rw [← Finset.sum_mul, hz1, one_mul]
  -- lower end
  have lo : Lmax ≤ selection b z d Lmax :=
    (sum_const Lmax).symm.le.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_branch_of_le hb (hd i) (hmax i) hLmax).1 (hz i).le)
  have lo' : (∃ i, d i < dmax) → Lmax < selection b z d Lmax := by
    rintro ⟨j, hj⟩
    have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => z i * Lmax)
      (g := fun i => z i * branch b (d i) Lmax)
      (fun i _ => mul_le_mul_of_nonneg_left
        (le_branch_of_le hb (hd i) (hmax i) hLmax).1 (hz i).le)
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left
        ((le_branch_of_le hb (hd j) (hmax j) hLmax).2 hj) (hz j)⟩
    rw [sum_const] at h
    exact h
  -- upper end
  have hi : selection b z d Lmin ≤ Lmin :=
    (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (branch_le_of_le hb hdmin (hmin i) hLmin).1
        (hz i).le).trans (sum_const Lmin).le
  have hi' : (∃ i, dmin < d i) → selection b z d Lmin < Lmin := by
    rintro ⟨j, hj⟩
    have h := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun i => z i * branch b (d i) Lmin) (g := fun i => z i * Lmin)
      (fun i _ => mul_le_mul_of_nonneg_left
        (branch_le_of_le hb hdmin (hmin i) hLmin).1 (hz i).le)
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left
        ((branch_le_of_le hb hdmin (hmin j) hLmin).2 hj) (hz j)⟩
    rw [sum_const] at h
    exact h
  refine ⟨?_, ?_, fun h => (lt_selection_iff hb.le hz hd hL hLmax.1).mp (lo' h),
    fun h => (selection_lt_iff hb.le hz hd hL hLmin.1).mp (hi' h)⟩
  · by_contra hc
    push Not at hc
    exact absurd lo (not_le.mpr ((selection_lt_iff hb.le hz hd hL hLmax.1).mpr hc))
  · by_contra hc
    push Not at hc
    exact absurd hi (not_le.mpr ((lt_selection_iff hb.le hz hd hL hLmin.1).mpr hc))


/-- If every active type has the same number `m` of sheets, (4) reduces to one
branch. -/
theorem selection_const {ι : Type*} [Fintype ι] {b : ℝ} {z : ι → ℝ}
    (hz1 : ∑ i, z i = 1) (m l : ℝ) :
    selection b z (fun _ => m) l = branch b m l := by
  unfold selection
  rw [← Finset.sum_mul, hz1, one_mul]

/-- **Paper I, Theorem C, pressure gap (part c).**
Positive integer sheet numbers `d i`, positive weights `z i` with sum one,
`b = r - 1 > 0`, and `x` the root of `log x = r (x - 1)` in `(0, 1/r)`.
For the unique positive root `L = τ j` of (4):
`b < L_{max d} ≤ L ≤ L_{min d} ≤ r (1 - x)`, the two middle inequalities are
strict when the sheet numbers differ, and `L = r (1 - x)` exactly when all
active types are one-sheeted. -/
theorem pressure_gap_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {b : ℝ} {z : ι → ℝ}
    {d : ι → ℕ} (hb : 0 < b) (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1)
    (hd : ∀ i, 0 < d i) {L : ℝ} (hL : IsRoot b z (fun i => (d i : ℝ)) L)
    {x : ℝ} (hx : x ∈ Ioo 0 (1 / (b + 1))) (hxe : log x = (b + 1) * (x - 1)) :
    ∃ Lmax Lmin : ℝ,
      IsBranchRoot b (Finset.univ.sup' Finset.univ_nonempty d : ℕ) Lmax ∧
      IsBranchRoot b (Finset.univ.inf' Finset.univ_nonempty d : ℕ) Lmin ∧
      b < Lmax ∧ Lmax ≤ L ∧ L ≤ Lmin ∧ Lmin ≤ (b + 1) * (1 - x) ∧
      ((∃ i j, d i ≠ d j) → Lmax < L ∧ L < Lmin) ∧
      (L = (b + 1) * (1 - x) ↔ ∀ i, d i = 1) := by
  set dmax := Finset.univ.sup' Finset.univ_nonempty d
  set dmin := Finset.univ.inf' Finset.univ_nonempty d
  have hmax : ∀ i, d i ≤ dmax := fun i => Finset.le_sup' d (Finset.mem_univ i)
  have hmin : ∀ i, dmin ≤ d i := fun i => Finset.inf'_le d (Finset.mem_univ i)
  obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hdmin : 0 < dmin := by rw [show dmin = d imin from himin]; exact hd imin
  have hdR : ∀ i, (0:ℝ) < d i := fun i => Nat.cast_pos.mpr (hd i)
  have hdminR : (0:ℝ) < dmin := Nat.cast_pos.mpr hdmin
  have hdmaxR : (0:ℝ) < dmax := Nat.cast_pos.mpr (hdmin.trans_le ((hmin imin).trans (hmax imin)))
  obtain ⟨Lmax, hLmax, -⟩ := branch_root hb hdmaxR
  obtain ⟨Lmin, hLmin, -⟩ := branch_root hb hdminR
  have hL1 : IsBranchRoot b 1 ((b + 1) * (1 - x)) :=
    (branchRoot_one hb).mpr ⟨x, hx, hxe, rfl⟩
  have hbw := root_between hb hz hz1 hdR hL hdminR (fun i => Nat.cast_le.mpr (hmin i))
    (fun i => Nat.cast_le.mpr (hmax i)) hLmin hLmax
  have hmin1 : Lmin ≤ (b + 1) * (1 - x) := by
    rcases Nat.lt_or_ge 1 dmin with h | h
    · exact (branchRoot_strictAnti hb one_pos (by exact_mod_cast h) hL1 hLmin).le
    · have : dmin = 1 := le_antisymm h hdmin
      rw [this, Nat.cast_one] at hLmin
      obtain ⟨L1, -, hu⟩ := branch_root hb (one_pos : (0:ℝ) < 1)
      exact ((hu _ hLmin).trans (hu _ hL1).symm).le
  refine ⟨Lmax, Lmin, hLmax, hLmin, lt_branchRoot hb hdmaxR hLmax, hbw.1, hbw.2.1, hmin1,
    ?_, ?_⟩
  · rintro ⟨i, j, hij⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨hbw.2.2.1 ⟨i, by exact_mod_cast h.trans_le (hmax j)⟩,
        hbw.2.2.2 ⟨j, by exact_mod_cast (hmin i).trans_lt h⟩⟩
    · exact ⟨hbw.2.2.1 ⟨j, by exact_mod_cast h.trans_le (hmax i)⟩,
        hbw.2.2.2 ⟨i, by exact_mod_cast (hmin j).trans_lt h⟩⟩
  · constructor
    · intro hEq i
      by_contra hne
      have h1 : 1 < d i := lt_of_le_of_ne (hd i) (Ne.symm hne)
      have hb1 := root_between hb hz hz1 hdR hL one_pos
        (fun j => by exact_mod_cast hd j) (fun j => Nat.cast_le.mpr (hmax j)) hL1 hLmax
      exact absurd hEq (hb1.2.2.2 ⟨i, by exact_mod_cast h1⟩).ne
    · intro hall
      have hconst : (fun i => (d i : ℝ)) = fun _ => 1 := by
        funext i; rw [hall i, Nat.cast_one]
      rw [hconst] at hL
      have hL' : IsBranchRoot b 1 L := ⟨hL.1, by rw [← selection_const hz1]; exact hL.2⟩
      obtain ⟨L1, -, hu⟩ := branch_root hb (one_pos : (0:ℝ) < 1)
      exact (hu _ hL').trans (hu _ hL1).symm

/-! ### Low-pressure fractions and the balance identity (Theorem C(c)) -/

/-- Balance identity used in Theorem C(c): with `y = 1 - ∑ z i e^{-d i L}`,
`L - b y - ∑ (z i / d i)(1 - e^{-d i L}) = L - F(L)`. -/
theorem balance {ι : Type*} [Fintype ι] (b : ℝ) {z d : ι → ℝ} (hz1 : ∑ i, z i = 1)
    (hd : ∀ i, d i ≠ 0) (L : ℝ) :
    L - b * (1 - ∑ i, z i * exp (-(d i * L)))
        - ∑ i, z i / d i * (1 - exp (-(d i * L))) = L - selection b z d L := by
  have e : ∀ i, z i * branch b (d i) L =
      b * (z i - z i * exp (-(d i * L))) + z i / d i * (1 - exp (-(d i * L))) := by
    intro i
    have := hd i
    unfold branch
    field_simp
  have hs : selection b z d L = b * (1 - ∑ i, z i * exp (-(d i * L)))
      + ∑ i, z i / d i * (1 - exp (-(d i * L))) := by
    unfold selection
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hz1]
  rw [hs]
  ring

/-- The coexistence condition of Theorem C(c) characterizes the root of the gap equation. -/
theorem balance_iff_root {ι : Type*} [Fintype ι] {b : ℝ} {z d : ι → ℝ}
    (hz1 : ∑ i, z i = 1) (hd : ∀ i, d i ≠ 0) {L : ℝ} (hL : 0 < L) :
    L - b * (1 - ∑ i, z i * exp (-(d i * L)))
        - ∑ i, z i / d i * (1 - exp (-(d i * L))) = 0 ↔ IsRoot b z d L := by
  rw [balance b hz1 hd L, sub_eq_zero]
  exact ⟨fun h => ⟨hL, h.symm⟩, fun h => h.2.symm⟩

/-- The low-pressure fractions `z i e^{-d i L}` are positive, smaller than the
high-pressure fractions `z i`, and the remaining fraction `y` lies in `(0,1)`. -/
theorem low_fractions {ι : Type*} [Fintype ι] [Nonempty ι] {z d : ι → ℝ}
    (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1) (hd : ∀ i, 0 < d i) {L : ℝ} (hL : 0 < L) :
    (∀ i, 0 < z i * exp (-(d i * L)) ∧ z i * exp (-(d i * L)) < z i) ∧
      0 < 1 - ∑ i, z i * exp (-(d i * L)) ∧ 1 - ∑ i, z i * exp (-(d i * L)) < 1 := by
  have each : ∀ i, 0 < z i * exp (-(d i * L)) ∧ z i * exp (-(d i * L)) < z i := by
    intro i
    refine ⟨mul_pos (hz i) (exp_pos _), ?_⟩
    have : exp (-(d i * L)) < 1 := exp_lt_one_iff.mpr (by nlinarith [hd i])
    nlinarith [hz i]
  refine ⟨each, ?_, ?_⟩
  · have : ∑ i, z i * exp (-(d i * L)) < ∑ i, z i :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => (each i).2
    linarith
  · have : 0 < ∑ i, z i * exp (-(d i * L)) :=
      Finset.sum_pos (fun i _ => (each i).1) Finset.univ_nonempty
    linarith

/-! ### All active types with the same number of sheets (part b) -/

/-- The second term `S(x)` of Theorem C(b) for `m` sheets and type weight `W`. -/
def equalSheetEntropy (b m W x : ℝ) : ℝ :=
  b * (x + (1 - x) * log (1 - x)) + x / m * (1 + log W - log x)

theorem equalSheet_objective {b m W : ℝ} (hm : m ≠ 0) (x : ℝ) :
    m * equalSheetEntropy b m W x =
      Phase.objective (1 + m * b) (1 + m * b + log W) x := by
  unfold equalSheetEntropy Phase.objective Phase.entropy
  field_simp
  ring

/-- **Theorem C(b).** With `D = 1 + m (r - 1)`, `b = r - 1`, the maximizers of
`S(y) + v Δ y` on `[0,1]` are exactly `x_D` and `1` at
`v = (m Δ)⁻¹ log (x_D (1 - x_D)^{D-1} / W)`. -/
theorem equalSheet_coexistence {b m W Δ : ℝ} (hb : 0 < b) (hm : 0 < m) (hW : 0 < W)
    (hΔ : 0 < Δ) :
    ∃ x ∈ Ioo 0 (1 / (1 + m * b)), log x = (1 + m * b) * (x - 1) ∧
      ∀ y ∈ Icc (0:ℝ) 1,
        let v := (m * Δ)⁻¹ * log (x * (1 - x) ^ (m * b) / W)
        equalSheetEntropy b m W y + v * Δ * y ≤ equalSheetEntropy b m W 1 + v * Δ * 1 ∧
        (equalSheetEntropy b m W y + v * Δ * y = equalSheetEntropy b m W 1 + v * Δ * 1 ↔
          y = x ∨ y = 1) := by
  have hD : 1 < 1 + m * b := by nlinarith
  obtain ⟨x, hx, he, hmax⟩ := Phase.coexistence hD
  have hx1 : x < 1 := hx.2.trans_le (by rw [div_le_one (by linarith)]; linarith)
  refine ⟨x, hx, he, fun y hy => ?_⟩
  dsimp only
  have h1x : 0 < 1 - x := by linarith
  have hr : 0 < (1 - x) ^ (m * b) := rpow_pos_of_pos h1x _
  have hlog : log (x * (1 - x) ^ (m * b) / W) = log x + (m * b) * log (1 - x) - log W := by
    rw [log_div (mul_pos hx.1 hr).ne' hW.ne', log_mul hx.1.ne' hr.ne', log_rpow h1x]
  have key : ∀ t, m * (equalSheetEntropy b m W t +
      (m * Δ)⁻¹ * log (x * (1 - x) ^ (m * b) / W) * Δ * t) =
      Phase.objective (1 + m * b) (1 + m * b + log x + (1 + m * b - 1) * log (1 - x)) t := by
    intro t
    rw [mul_add, equalSheet_objective hm.ne', hlog]
    unfold Phase.objective
    field_simp
    ring
  obtain ⟨hle, hiff⟩ := hmax y hy
  rw [← key y, ← key 1] at hle hiff
  refine ⟨le_of_mul_le_mul_left hle hm, ?_⟩
  rw [← hiff]
  constructor
  · intro h; rw [h]
  · intro h; exact mul_left_cancel₀ hm.ne' h

/-- In the equal-sheet case the root of the gap equation is `L_m = (b + 1/m)(1 - x_D)`,
`D = 1 + m b`; for `m = 1` this is `r (1 - x_r)`, the value of Theorem A. -/
theorem equalSheet_root {ι : Type*} [Fintype ι] {b m : ℝ} {z : ι → ℝ} (hb : 0 < b)
    (hm : 0 < m) (hz1 : ∑ i, z i = 1) {L : ℝ} :
    IsRoot b z (fun _ => m) L ↔ ∃ x ∈ Ioo 0 (1 / (1 + b * m)),
      log x = (1 + b * m) * (x - 1) ∧ L = (b + 1 / m) * (1 - x) := by
  rw [← branchRoot_iff hb hm]
  simp only [IsRoot, IsBranchRoot, selection_const hz1]

end IsingGraphCovers.Selection
