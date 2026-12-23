module
public import IsingGraphCovers.Paper04.Heat

/-! From contraction on one-site differences to a uniform mixing time. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Heat
open Real Finset Chain
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {W : Spin V → ℝ}

def gibbs (W : Spin V → ℝ) (s : Spin V) := W s / ∑ u, W u

theorem iterate (K : Spin V → Spin V → ℝ) (f : Spin V → ℝ) (k : ℕ) :
    action (power K k) f = (action K)^[k] f := by
  induction k generalizing f with
  | zero => ext; simp [action,power]
  | succ k ih =>
    rw [Function.iterate_succ_apply,← ih]
    funext s
    simp only [action,power,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]

variable [Nonempty V]
theorem invariant (pos : ∀ s, 0 < W s) (f : Spin V → ℝ) (k : ℕ) :
    ∑ s, W s * (action (kernel W))^[k] f s = ∑ s, W s * f s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',← ih]
    simp only [action,mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul,(reversible W).stationary (stochastic pos) y]

theorem contraction (pos : ∀ s, 0 < W s) {a : ℝ} (inf : Influence W a)
    (ha : 0 ≤ a) {f : Spin V → ℝ} (hf : Lip 1 f) (k : ℕ) :
    Lip ((1-(1-a)/N V)^k) ((action (kernel W))^[k] f) := by
  have hN : 1 ≤ N V := by unfold N; exact_mod_cast Fintype.card_pos (α := V)
  have hn : 0 ≤ 1-(1-a)/N V := sub_nonneg.mpr ((div_le_one N_pos).mpr (by linarith))
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact contracts pos inf ih (pow_nonneg hn _)

/-- A sufficient number of single-site updates. -/
theorem mixed (pos : ∀ s, 0 < W s) {a : ℝ} (inf : Influence W a)
    (ha : 0 ≤ a) (lt : a < 1) {k : ℕ}
    (hk : N V * log (4 * N V) / (1-a) ≤ (k : ℝ)) :
    Mixed (kernel W) (gibbs W) k := by
  have hN : 1 ≤ N V := by unfold N; exact_mod_cast Fintype.card_pos (α := V)
  have hp : 0 < N V := N_pos
  have hn : 0 ≤ 1-(1-a)/N V := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have dec : N V * (1-(1-a)/N V)^k ≤ 1/4 := by
    have h : 1-(1-a)/N V ≤ exp (-((1-a)/N V)) := by linarith [add_one_le_exp (-((1-a)/N V))]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h k) hp.le).trans
    have e : (k:ℝ) * -((1-a)/N V) ≤ -log (4 * N V) := by
      rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hp,mul_comm (log _)]
      exact (div_le_iff₀ (sub_pos.mpr lt)).mp hk
    rw [← exp_natCast_mul]
    refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) hp.le).trans_eq ?_
    rw [exp_neg,exp_log (by positivity)]
    field_simp
  intro z S
  let f := fun u : Spin V => if u ∈ S then (1:ℝ) else 0
  have hf : Lip 1 f := by
    intro i s u _
    unfold f
    split <;> split <;> norm_num
  let g := (action (kernel W))^[k] f
  have osc (s) : |g s - g z| ≤ 1/4 :=
    (oscillation (contraction pos inf ha hf k) s z univ (by simp)).trans (by rw [card_univ]; exact dec)
  have eg : ∑ u ∈ S, power (kernel W) k z u = g z := by
    unfold g
    rw [← iterate]
    simp [f,action, mul_ite]
  have av : ∑ u ∈ S, gibbs W u = (∑ s, W s * g s) / ∑ s, W s := by
    unfold g gibbs
    rw [invariant pos]
    simp [f,mul_ite,sum_div]
  have total : 0 < ∑ u, W u := sum_pos (fun i _ => pos i) univ_nonempty
  rw [av,eg,div_sub' total.ne',abs_div,abs_of_pos total,div_le_iff₀ total]
  rw [sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [← mul_sub,abs_mul,abs_of_pos (pos s),mul_comm (1/4:ℝ)]
  exact mul_le_mul_of_nonneg_left (osc s) (pos s).le

end IsingGraphCovers.Heat
