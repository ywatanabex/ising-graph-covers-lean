module
public import IsingGraphCovers.Paper03.Disk

/-! Multivariate Lee–Yang nonvanishing. Scale both endpoint activities
by z before inserting an edge. The configurations with opposite spins
supply exactly the middle term of the resulting quadratic. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Disk
open Finset Real Polynomial
variable {V E : Type} [Fintype V] [DecidableEq V] (G : Graph V E) (J : E → ℝ)

def edge (s : Spin V) (e : E) : ℂ :=
  if s (G.src e) = s (G.dst e) then 1 else exp (-2 * J e)

def weight (F : Finset E) (x : V → ℂ) (s : Spin V) :=
  (∏ e ∈ F, edge G J s e) * ∏ i, if s i then x i else 1

def scale (e : E) (x : V → ℂ) (z : ℂ) (i : V) :=
  x i * ((if G.src e = i then z else 1) * (if G.dst e = i then z else 1))

theorem scale_weight (e : E) (F : Finset E) (x : V → ℂ) (s : Spin V) (z : ℂ) :
    weight G J F (scale G e x z) s =
    weight G J F x s * ((if s (G.src e) then z else 1)*(if s (G.dst e) then z else 1)) := by
  let f (a i : V) := if a = i then (if s a then z else 1) else 1
  have h (i) : (if s i then scale G e x z i else 1) =
      (if s i then x i else 1) * (f (G.src e) i * f (G.dst e) i) := by
    by_cases h1 : G.src e = i <;> by_cases h2 : G.dst e = i <;>
      cases h : s i <;> simp [scale,f,h1,h2,h]
  have a (v) : ∏ i, f v i = if s v then z else 1 := by
    unfold f
    rw [prod_ite_eq,ite_eq_left (mem_univ _)]
  unfold weight
  simp_rw [h,prod_mul_distrib,a,mul_assoc]

theorem disk (hJ : ∀ e, 0 ≤ J e) (F : Finset E) (x : V → ℂ)
    (hx : ∀ i, ‖x i‖ < 1) : ∑ s, weight G J F x s ≠ 0 := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty =>
    have eq := Fintype.prod_sum (fun i (b : Bool) => if b then x i else 1)
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at eq
    simp only [weight,prod_empty,one_mul]
    rw [← eq]
    apply prod_ne_zero_iff.mpr
    intro i _ e
    have := hx i
    rw [eq_neg_of_add_eq_zero_left e] at this
    simp at this
  | @insert e F he ih =>
    let w := weight G J F x
    let a (s : Spin V) := if s (G.src e) = false ∧ s (G.dst e) = false then w s else 0
    let b (s : Spin V) := if s (G.src e) ≠ s (G.dst e) then w s else 0
    let c (s : Spin V) := if s (G.src e) = true ∧ s (G.dst e) = true then w s else 0
    have quad (z : ℂ) (hz : ‖z‖ ≤ 1) :
        (∑ s, a s) + (∑ s, b s)*z + (∑ s, c s)*z^2 ≠ 0 := by
      have h (i : V) : ‖scale G e x z i‖ < 1 := by
        rw [scale,norm_mul,norm_mul]
        apply lt_of_le_of_lt _ (hx i)
        apply mul_le_of_le_one_right (norm_nonneg _)
        apply le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) <;> split <;> simp [hz]
      convert ih _ h using 1
      rw [sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro s _
      rw [scale_weight]
      cases l : s (G.src e) <;> cases r : s (G.dst e) <;> simp [a,b,c,w,l,r,sq]
    convert damp _ _ _ quad (exp (-2*J e)) (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith [hJ e])) using 1
    rw [sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    unfold weight
    rw [prod_insert he]
    cases l : s (G.src e) <;> cases r : s (G.dst e) <;>
      simp [edge,a,b,c,w,l,r,weight] <;> ring

variable [Fintype E]

theorem univariate (z : ℂ) :
    (G.activity J).eval z = ∑ s, weight G J univ (fun _ => z) s := by
  rw [Graph.activity,eval_finsetSum]
  apply sum_congr rfl
  intro s _
  rw [eval_mul,eval_C,eval_pow,eval_X,weight,Graph.plus,prod_ite,prod_const,prod_const_one,
    mul_one,Graph.cutWeight,mul_sum,Real.exp_sum,Complex.ofReal_prod]
  congr 1
  apply prod_congr rfl
  intro e _
  by_cases h : s (G.src e) = s (G.dst e) <;> simp [edge,h]

theorem reciprocal (z : ℂ) (hz : z ≠ 0) :
    (G.activity J).eval z = (G.activity J).eval z⁻¹ * z^(Fintype.card V) := by
  rw [univariate,univariate,sum_mul]
  apply Fintype.sum_equiv (Graph.flip (fun _ => true))
  intro s
  have h (e) : edge G J (Graph.flip (fun _ => true) s) e = edge G J s e := by
    simp [Graph.flip,edge]
  unfold weight
  simp_rw [h]
  rw [mul_assoc,← card_univ,← prod_const,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  cases hi : s i <;> simp [Graph.flip,hi,hz]

theorem lee_yang (hJ : ∀ e, 0 ≤ J e) {z : ℂ} (hz : z ∈ G.fieldZeros J) : ‖z‖ = 1 := by
  have h := (Polynomial.mem_roots (G.activity_ne_zero J)).mp hz
  change (G.activity J).eval z = 0 at h
  have ne (a : ℂ) (ha : ‖a‖ < 1) : (G.activity J).eval a ≠ 0 := by
    rw [univariate]
    exact disk G J hJ _ _ (fun _ => ha)
  rcases lt_trichotomy ‖z‖ 1 with l|e|r
  · exact (ne z l h).elim
  · exact e
  have p := G.fieldZeros_ne_zero J hz
  rw [reciprocal G J z p] at h
  exact (mul_ne_zero (ne _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ r))
    (pow_ne_zero _ p) h).elim

end IsingGraphCovers.Disk
