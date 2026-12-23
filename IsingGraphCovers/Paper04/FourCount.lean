module
public import IsingGraphCovers.Paper04.FacePacking

/-! A finite lower estimate for the true residual moment, including all four faces. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.FourFaces
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Residual Faces
variable {m k : ℕ} {J q : ℝ}

theorem finite_lower (H : Law J) (ht : 0 < tanh J) (hq : 0 ≤ q) (hm : 2*k+5 ≤ m) :
    (m.descFactorial (6*k):ℝ) * ((m-2*k-4).factorial:ℝ)^3 *
      exp (q * (4*k*aTri (tanh J))) ≤
      (k.factorial:ℝ)^4 * ((m.factorial:ℝ)^3 * rest J m q) := by
  let W := fun w : Wiring Three m =>
    exp (q*base.gain (couplings J) 0 (P J) (liftTuple (tree 0) w))
  let F := free Three m
  have eq : (m.factorial:ℝ)^3 * rest J m q = ∑ w ∈ F, W w := by
    have e : Fintype.card Three = 3 := (chords (tree 0) conn).trans rank
    rw [rest,Graph.residual_aligned (tree 0),Residual.mean,denom,e,
      mul_div_cancel₀ _ (by positivity)]
    rfl
  have cnt : Fintype.card (Plan m k) = m.descFactorial (6*k) := by
    simp [Plan,E,Fintype.card_embedding_eq]
  let L := ((m-2*k-4).factorial:ℝ)^3 * exp (q * (4*k*aTri (tanh J)))
  rw [eq,← cnt,mul_assoc]
  calc
    _ = ∑ _ : Plan m k, L := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ ∑ a : Plan m k, ∑ w ∈ F, if w ∈ trials a then W w else 0 := by
      apply sum_le_sum
      intro a _
      have sub : trials a ⊆ F := fun w hw => event.free (mem_filter.mp hw).2
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
      have sz : ((m-2*k-4).factorial:ℝ)^3 ≤ (trials a).card := by
        exact_mod_cast trials_count a hm
      unfold L
      apply (mul_le_mul_of_nonneg_right sz (exp_pos _).le).trans
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro w hw
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (event.gain (mem_filter.mp hw).2 H ht) hq)
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro w _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast orders_le w k) (exp_pos _).le

theorem factorial_log (k : ℕ) :
    log (k.factorial:ℝ) ≤ k*log k - k + (1+log k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases h : k = 0
    · subst k; norm_num
    have hp : 0 < (k:ℝ) := by positivity
    have t := log_le_sub_one_of_pos (div_pos hp (show 0 < (k:ℝ)+1 by positivity))
    rw [log_div hp.ne' (by positivity),le_sub_iff_add_le,le_div_iff₀ (by positivity)] at t
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    linarith

theorem log_lower (H : Law J) (ht : 0 < tanh J) (hq : 0 ≤ q) (hm : 6*k+5 ≤ m)
    (hk : 0 < k) (hb : (k:ℝ) ≤ exp (aTri (tanh J)*q)) :
    0 < rest J m q ∧
    4*k + 6*k*log (1-6*k/(m:ℝ)) - (4+16*log m) ≤ log (rest J m q) := by
  have hp : 0 < m := by omega
  have p : 0 < (m:ℝ) := by positivity
  have pos : 0 < (m:ℝ)-6*k := sub_pos.mpr (by exact_mod_cast (by omega : 6*k < m))
  have a : ((m:ℝ)-6*k)^(6*k) ≤ m.descFactorial (6*k) := by
    apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_sub_le_descFactorial m (6*k)))
    rw [Nat.cast_pow,Nat.cast_sub (by omega)]
    push_cast
    apply pow_le_pow_left₀ pos.le (by linarith)
  have b : (m.factorial:ℝ) ≤ ((m-2*k-4).factorial:ℝ)*m^(2*k+4) := by
    rw [Nat.sub_sub]
    exact_mod_cast (Nat.factorial_mul_descFactorial (show 2*k+4 ≤ m by omega)).symm.trans_le
      (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..))
  have c := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity :
      (0:ℝ) ≤ ((m-2*k-4).factorial:ℝ)^3)) (exp_pos _).le).trans
    (finite_lower H ht hq (by omega))
  have hc := lt_of_lt_of_le (by positivity) c
  have hr : 0 < rest J m q := pos_of_mul_pos_right
    (pos_of_mul_pos_right hc (by positivity)) (by positivity)
  refine ⟨hr,?_⟩
  have e := log_le_log (by positivity) c
  have u := log_le_log (by positivity) b
  repeat rw [log_mul (by positivity) (by positivity)] at e
  rw [log_mul (by positivity) (by positivity)] at u
  simp only [log_pow,log_exp] at e u
  push_cast at e u
  have s := log_le_log (show 0 < (k:ℝ) by positivity) hb
  rw [log_exp] at s
  have t := log_le_log (show 0 < (k:ℝ) by positivity) (by exact_mod_cast (by omega : k ≤ m) :
    (k:ℝ) ≤ m)
  rw [show 1-6*k/(m:ℝ) = (m-6*k)/(m:ℝ) by rw [sub_div,div_self p.ne'],
    log_div pos.ne' p.ne']
  linarith only [e,u,factorial_log k,t,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg k)]

end IsingGraphCovers.Tetrahedron.FourFaces
