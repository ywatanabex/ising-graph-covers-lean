module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Paper VI, §5. Doob transforms on the allowed transitions only.
Forbidden transitions (including immediate reversals) produce no log terms. -/
@[expose] public noncomputable section
open Finset Filter Topology
namespace IsingGraphCovers.PaperVI

variable {D : Type} [Fintype D]

structure Walk (allowed : D → D → Prop) where
  P : D → D → ℝ
  β : D → ℝ
  u : D → ℝ
  beta_pos : ∀ a, 0 < β a
  beta_lt : ∀ a, β a < 1
  perron_pos : ∀ a, 0 < u a
  row : ∀ a, ∑ b, P a b = 1
  step : ∀ a b, allowed a b → P a b = β b * u b / u a
  off : ∀ a b, ¬allowed a b → P a b = 0

namespace Walk
variable {allowed : D → D → Prop} (X Y : Walk allowed)

theorem pos {a b : D} (h : allowed a b) : 0 < X.P a b := by
  rw [X.step a b h]
  exact div_pos (mul_pos (X.beta_pos b) (X.perron_pos b)) (X.perron_pos a)

theorem nonneg (a b : D) : 0 ≤ X.P a b := by
  by_cases h : allowed a b
  · exact (X.pos h).le
  · rw [X.off a b h]

def cost (p : D → ℝ) := ∑ a, p a * (-Real.log (X.β a))

theorem cost_pos [Nonempty D] {p : D → ℝ} (hp : ∀ a, 0 < p a) : 0 < X.cost p :=
  sum_pos (fun i _ => mul_pos (hp i) (neg_pos.mpr
    (Real.log_neg (X.beta_pos i) (X.beta_lt i)))) univ_nonempty

def entropyRate (p : D → ℝ) :=
  ∑ a, p a * ∑ b, X.P a b * Real.log (X.P a b / Y.P a b)

private theorem point_gap {a b : D} (h : allowed a b) :
    X.P a b * Real.log (X.P a b / Y.P a b) - X.P a b + Y.P a b ≥ 0 ∧
    (X.P a b ≠ Y.P a b →
      0 < X.P a b * Real.log (X.P a b / Y.P a b) - X.P a b + Y.P a b) := by
  have hx := X.pos h
  have hy := Y.pos h
  have he : Real.log (X.P a b / Y.P a b) = -Real.log (Y.P a b / X.P a b) := by
    rw [Real.log_div hx.ne' hy.ne',Real.log_div hy.ne' hx.ne']; ring
  rw [he]
  constructor
  · have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at hl
    linarith
  · intro hn
    have hl := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hy hx)
      (fun e => hn.symm ((div_eq_one_iff_eq hx.ne').mp e))) hx
    rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at hl
    linarith

theorem entropy_pos {p : D → ℝ} (hp : ∀ a, 0 < p a) (hne : X.P ≠ Y.P) :
    0 < X.entropyRate Y p := by
  have aux (a : D) : (∑ b, X.P a b * Real.log (X.P a b / Y.P a b)) =
      ∑ b, (X.P a b * Real.log (X.P a b / Y.P a b) - X.P a b + Y.P a b) := by
    rw [sum_add_distrib,sum_sub_distrib,X.row,Y.row]; ring
  have hn (a b : D) : 0 ≤ X.P a b * Real.log (X.P a b / Y.P a b) - X.P a b + Y.P a b := by
    by_cases h : allowed a b
    · exact (X.point_gap Y h).1
    · simp [X.off a b h,Y.off a b h]
  obtain ⟨a,b,hab⟩ : ∃ a b, X.P a b ≠ Y.P a b := by
    by_contra! he
    exact hne (funext fun a => funext (he a))
  have h : allowed a b := by
    by_contra hh
    exact hab ((X.off a b hh).trans (Y.off a b hh).symm)
  unfold entropyRate
  simp_rw [aux]
  exact sum_pos' (fun i _ => mul_nonneg (hp i).le (sum_nonneg fun j _ => hn i j))
    ⟨a,mem_univ _,mul_pos (hp a) (sum_pos' (fun j _ => hn a j)
      ⟨b,mem_univ _,(X.point_gap Y h).2 hab⟩)⟩

/-- The logarithm of the ratio of Perron eigenvectors is a telescoping term. -/
theorem cost_gap {p : D → ℝ} (stat : ∀ b, ∑ a, p a * X.P a b = p b) :
    Y.cost p = X.cost p + X.entropyRate Y p := by
  let v := fun a => Real.log (X.u a) - Real.log (Y.u a)
  let d := fun b => Real.log (X.β b) - Real.log (Y.β b)
  have term (a b : D) : X.P a b * Real.log (X.P a b / Y.P a b) =
      X.P a b * (d b + v b) - X.P a b * v a := by
    by_cases h : allowed a b
    · rw [Real.log_div (X.pos h).ne' (Y.pos h).ne',X.step a b h,Y.step a b h,
        Real.log_div (mul_pos (X.beta_pos b) (X.perron_pos b)).ne' (X.perron_pos a).ne',
        Real.log_div (mul_pos (Y.beta_pos b) (Y.perron_pos b)).ne' (Y.perron_pos a).ne',
        Real.log_mul (X.beta_pos b).ne' (X.perron_pos b).ne',
        Real.log_mul (Y.beta_pos b).ne' (Y.perron_pos b).ne']
      unfold d v; ring
    · simp [X.off a b h]
  have act (f : D → ℝ) : (∑ a, p a * ∑ b, X.P a b * f b) = ∑ b, p b * f b := by
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul,stat]
  unfold entropyRate
  simp_rw [term,sum_sub_distrib,← sum_mul,X.row,one_mul,mul_sub]
  rw [sum_sub_distrib,act (fun b => d b + v b)]
  unfold cost d
  simp only [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem separated {p : D → ℝ} (hp : ∀ a, 0 < p a)
    (stat : ∀ b, ∑ a, p a * X.P a b = p b) (hne : X.P ≠ Y.P) :
    X.cost p < Y.cost p := by
  rw [X.cost_gap Y stat]
  exact lt_add_of_pos_right _ (X.entropy_pos Y hp hne)

/-- Under the two pathwise laws of large numbers in X's window, the
same path eventually lies strictly above every fixed window for Y. -/
theorem disjoint_windows [Nonempty D] {p : D → ℝ} (hp : ∀ a, 0 < p a)
    (stat : ∀ b, ∑ a, p a * X.P a b = p b) (hne : X.P ≠ Y.P)
    {ι : Type} {l : Filter ι} {n T S' : ι → ℝ}
    (ht : Tendsto T l atTop) (hn : ∀ᶠ i in l, n i ≠ 0)
    (hlen : Tendsto (fun i => n i / T i) l (𝓝 (1 / X.cost p)))
    (hcost : Tendsto (fun i => S' i / n i) l (𝓝 (Y.cost p))) (L : ℝ) :
    ∀ᶠ i in l, T i + L < S' i := by
  have h := hlen.mul hcost
  have hgap : 1 < 1 / X.cost p * Y.cost p := by
    rw [one_div,inv_mul_eq_div,lt_div_iff₀ (X.cost_pos hp),one_mul]
    exact X.separated Y hp stat hne
  have h' := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := L)).div_atTop ht)
  rw [add_zero] at h'
  filter_upwards [hn,ht.eventually (eventually_gt_atTop 0),
    h'.eventually_lt h hgap] with i hi hti hle
  have e : 1 + L / T i < S' i / T i := by
    convert hle using 1
    field_simp
  exact (div_lt_div_iff_of_pos_right hti).mp (by rwa [add_div,div_self hti.ne'])

/-- Two predecessors entering the same vertex share a successor for
minimum degree ≥3. Here the required pairs are given explicitly. -/
theorem same_weights (he : X.P = Y.P) (rev : D → D) (hrev : Function.Involutive rev)
    (hx : ∀ b, X.β (rev b) = X.β b) (hy : ∀ b, Y.β (rev b) = Y.β b)
    (path : ∀ b, ∃ a c, allowed a b ∧ allowed a c ∧ allowed (rev b) c) (b : D) :
    X.β b = Y.β b := by
  let r (a : D) := Y.u a / X.u a
  have ratio {i j : D} (h : allowed i j) : X.β j * r i = Y.β j * r j := by
    have h' := congrFun (congrFun he i) j
    rw [X.step i j h,Y.step i j h] at h'
    have xi := X.perron_pos i
    have xj := X.perron_pos j
    have yi := Y.perron_pos i
    unfold r
    field_simp at h' ⊢
    linarith
  have rel (j : D) : X.β j * r (rev j) = Y.β j * r j := by
    obtain ⟨i,c,h₁,h₂,h₃⟩ := path j
    have er := mul_left_cancel₀ (X.beta_pos c).ne' ((ratio h₃).trans (ratio h₂).symm)
    rw [er,ratio h₁]
  have e := rel (rev b)
  rw [hrev b,hx,hy] at e
  have rs : 0 < r b + r (rev b) := add_pos
    (div_pos (Y.perron_pos _) (X.perron_pos _)) (div_pos (Y.perron_pos _) (X.perron_pos _))
  apply mul_right_cancel₀ rs.ne'
  rw [mul_add,mul_add,e,rel b,add_comm]

end Walk
end IsingGraphCovers.PaperVI
