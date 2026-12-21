module
public import IsingGraphCovers.Paper01.BetheTables
public import IsingGraphCovers.Paper01.CycleLift

/-! Elementary local entropy bounds for zero field, including zero cells.
No appeal to a uniqueness or a Bethe approximation theorem. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Bethe
open Real Filter Set
open scoped Topology Classical

private theorem entropy_quad {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    x-1 + (x-1)^2/9 ≤ x * log x := by
  have hp := sqrt_nonneg x
  have hs := sq_sqrt hx
  have hu : √x ≤ 2 := by nlinarith
  have bd : (x-1)^2 ≤ 9*(√x-1)^2 := by
    calc
      _ = (√x+1)^2*(√x-1)^2 := by rw [← mul_pow,show (√x+1)*(√x-1) = x-1 by
        nlinarith]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rcases hx.eq_or_lt with h|h
  · subst x;norm_num
  have h1 := log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos_of_pos h))
  rw [log_inv,log_sqrt hx] at h1
  have h2 : x * (√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv, div_eq_iff (sqrt_pos_of_pos h).ne']
    nlinarith
  linarith [mul_le_mul_of_nonneg_left h1 hx]

theorem binary_quad {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    binary x + (2*x-1)^2 / 9 ≤ log 2 := by
  have scale (y : ℝ) : 2*y*log (2*y) = 2*y*(log 2 + log y) := by
    by_cases hy : y = 0
    · simp [hy]
    rw [log_mul (by norm_num) hy]
  have a := entropy_quad (x := 2*x) (by linarith) (by linarith)
  have b := entropy_quad (x := 2*(1-x)) (by linarith) (by linarith)
  rw [scale] at a b
  unfold binary ent
  linarith

private def rho (J s : ℝ) := exp (J*s) / cosh J
private def score (q p r J s : ℝ) :=
  ent q + q * (log p + log r + J*s - log (cosh J))

private theorem ratios (J : ℝ) : rho J 1 = 1 + tanh J ∧ rho J (-1) = 1 - tanh J := by
  constructor
  · simpa [rho,sign,div_eq_iff (cosh_pos J).ne',mul_comm] using
      CycleLift.exp_bond J true true
  simpa [rho,sign,div_eq_iff (cosh_pos J).ne',sub_eq_add_neg,mul_comm] using
    CycleLift.exp_bond J true false

private theorem rewrite_score {p r : ℝ} (q J s : ℝ) (hp : 0 < p) (hr : 0 < r) :
    score q p r J s = q * (log (p*r*rho J s) - log q) := by
  have hρ : 0 < rho J s := div_pos (exp_pos _) (cosh_pos _)
  rw [log_mul (mul_pos hp hr).ne' hρ.ne',log_mul hp.ne' hr.ne',rho,
    log_div (exp_pos _).ne' (cosh_pos _).ne',log_exp]
  unfold score ent
  ring

private theorem cell {q p r : ℝ} (J s : ℝ) (hq : 0 ≤ q) (hp : q ≤ p) (hr : q ≤ r) :
    score q p r J s ≤ p*r*rho J s - q := by
  have hρ : 0 < rho J s := div_pos (exp_pos _) (cosh_pos _)
  rcases hq.eq_or_lt with h|h
  · subst q; simp [score, ent]; positivity
  rw [rewrite_score q J s (h.trans_le hp) (h.trans_le hr)]
  have hx := mul_pos (mul_pos (h.trans_le hp) (h.trans_le hr)) hρ
  have a := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div hx.ne' h.ne',le_sub_iff_add_le,le_div_iff₀ h] at a
  linarith

def corr (x y q : ℝ) := 1-2*((x-q)+(y-q))

private theorem identity (x y q J : ℝ) :
    joint x y q - binary x - binary y + J * corr x y q - log (cosh J) =
    score q x y J 1 + score (x-q) x (1-y) J (-1) +
    score (y-q) (1-x) y J (-1) + score (1-x-y+q) (1-x) (1-y) J 1 := by
  unfold score joint binary ent corr
  ring

theorem edge_upper (x y q J : ℝ) (hq : 0 ≤ q) (hx : q ≤ x) (hy : q ≤ y)
    (hxy : x+y ≤ 1+q) :
    joint x y q - binary x - binary y + J*corr x y q - log (cosh J) ≤
      tanh J * (2*x-1)*(2*y-1) := by
  rw [identity]
  have bd := add_le_add (add_le_add (add_le_add (cell J 1 hq hx hy)
    (cell (q := x-q) (p := x) (r := 1-y) J (-1) (by linarith) (by linarith) (by linarith)))
    (cell (q := y-q) (p := 1-x) (r := y) J (-1) (by linarith) (by linarith) (by linarith)))
    (cell (q := 1-x-y+q) (p := 1-x) (r := 1-y) J 1 (by linarith) (by linarith) (by linarith))
  rw [(ratios J).1,(ratios J).2] at bd
  exact bd.trans (le_of_eq (by ring))

theorem edge_equal (J : ℝ) :
    joint (1/2) (1/2) ((1+tanh J)/4) - binary (1/2) - binary (1/2) +
      J*corr (1/2) (1/2) ((1+tanh J)/4) - log (cosh J) = 0 := by
  have aux (s : ℝ) : score (1/2*(1/2)*rho J s) (1/2) (1/2) J s = 0 := by
    rw [rewrite_score _ _ _ (by norm_num) (by norm_num),sub_self,mul_zero]
  have p := aux 1
  have n := aux (-1)
  rw [(ratios J).1] at p
  rw [(ratios J).2] at n
  rw [identity]
  ring_nf at p n ⊢
  simp only [p,n,zero_mul,add_zero]

theorem binary_half : binary (1/2) = log 2 := by
  unfold binary ent
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num, one_div,log_inv]
  ring

end IsingGraphCovers.Bethe
