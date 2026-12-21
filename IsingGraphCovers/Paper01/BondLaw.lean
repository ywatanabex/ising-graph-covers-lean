module
public import IsingGraphCovers.Paper01.Pinning

/-! An edge-set expansion on the actual spin space. The external field
may have either sign. Conditioning on an additional equality costs at most two. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold.Bond
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : ℝ)

def field (s : Spin V) := ∏ v, exp (h * sign (s v) - |h|)
def agree (A : Finset E) (s : Spin V) := ∀ e ∈ A, s (G.src e) = s (G.dst e)
def volume (A : Finset E) (P : Spin V → Prop) :=
  ∑ s : Spin V with agree G A s ∧ P s, field h s
def factor (A : Finset E) := exp (-2 * ∑ e, J e) * ∏ e ∈ A, (exp (2 * J e) - 1)
def mass (A : Finset E) := factor J A * volume G h A (fun _ => True)

omit [Fintype E] [DecidableEq E] in
theorem nn (A : Finset E) (P : Spin V → Prop) : 0 ≤ volume G h A P :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (exp_pos _).le

omit [DecidableEq E] in
theorem factor_nn (hj : ∀ e, 0 ≤ J e) (A : Finset E) : 0 ≤ factor J A :=
  mul_nonneg (exp_pos _).le (prod_nonneg fun e _ =>
    sub_nonneg.mpr (one_le_exp_iff.mpr (by linarith [hj e])))

def oriented (b : Bool) := if b = decide (0 ≤ h) then (1:ℝ) else -1

omit [DecidableEq V] [Fintype V] in
theorem one_site (k : ℕ) :
    0 ≤ ∑ b : Bool, exp (h * sign b - |h|) * oriented h b ^ k := by
  have hx : exp (-2*|h|) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [abs_nonneg h])
  rcases Nat.even_or_odd k with he|ho
  · exact sum_nonneg fun b _ => mul_nonneg (exp_pos _).le (he.pow_nonneg _)
  by_cases hh : 0 ≤ h
  · simp [oriented,sign,hh,abs_of_nonneg hh,ho.neg_one_pow]
  have ht := le_of_not_ge hh
  simp [oriented,sign,hh,abs_of_nonpos ht,ho.neg_one_pow]
  rw [abs_of_nonpos ht] at hx
  ring_nf at hx ⊢
  linarith

omit [Fintype E] in
theorem correlation (A : Finset E) (k : V → ℕ) :
    0 ≤ ∑ s : Spin V with agree G A s, field h s * ∏ v, oriented h (s v)^k v := by
  induction A using Finset.induction_on generalizing k with
  | empty =>
    simp only [agree,Finset.notMem_empty,false_implies,implies_true,filter_true,field,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v b => exp (h*sign b - |h|) * oriented h b ^ k v)]
    exact prod_nonneg fun _ _ => one_site ..
  | @insert e A _ ih =>
    let d := fun (v : V) => if v = G.src e then 1 else (0:ℕ)
    let f := fun (v : V) => if v = G.dst e then 1 else (0:ℕ)
    let l := fun v => k v + (d v + f v)
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
    refine (add_nonneg (ih k) (ih l)).trans_eq ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun s _ => ?_
    have eq : (∏ v, oriented h (s v) ^ l v) =
        (∏ v, oriented h (s v) ^ k v) * (oriented h (s (G.src e))*oriented h (s (G.dst e))) := by
      simp only [l,pow_add,Finset.prod_mul_distrib]
      simp [d,f]
    have b : oriented h (s (G.src e))*oriented h (s (G.dst e)) =
        if s (G.src e) = s (G.dst e) then 1 else -1 := by
      cases s (G.src e) <;> cases s (G.dst e) <;> cases hd : decide (0 ≤ h) <;>
        simp [oriented,hd]
    rw [eq,b]
    have ins : agree G (insert e A) s ↔ s (G.src e) = s (G.dst e) ∧ agree G A s := by simp [agree]
    by_cases ha : agree G A s <;> by_cases hb : s (G.src e) = s (G.dst e) <;>
      simp [ins,ha,hb]
    ring

omit [Fintype E] in
theorem opening (A : Finset E) (e : E) :
    volume G h A (fun _ => True) ≤ 2 * volume G h (insert e A) (fun _ => True) := by
  let k := fun v => (if v = G.src e then 1 else 0) + (if v = G.dst e then 1 else (0:ℕ))
  have aux (x y : Bool) : oriented h x * oriented h y = if x = y then 1 else -1 := by
    cases x <;> cases y <;> cases hd : decide (0 ≤ h) <;> simp [oriented,hd]
  have hc := correlation G h A k
  apply le_trans (le_add_of_nonneg_right (a := volume G h A (fun _ => True)) hc)
  simp only [volume,and_true,← sum_add_distrib,Finset.mul_sum,sum_filter]
  refine sum_le_sum fun s _ => ?_
  have ins : agree G (insert e A) s ↔ s (G.src e) = s (G.dst e) ∧ agree G A s := by simp [agree]
  have eq : (∏ v, oriented h (s v)^k v) =
      if s (G.src e) = s (G.dst e) then 1 else -1 := by
    rw [← aux]
    simp only [k,pow_add,Finset.prod_mul_distrib]
    simp
  rw [eq]
  by_cases ha : agree G A s <;> by_cases hb : s (G.src e) = s (G.dst e) <;>
    simp [ins,ha,hb]
  linarith

end IsingGraphCovers.Cold.Bond
