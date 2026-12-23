module
public import IsingGraphCovers.Paper04.Mixing
public import IsingGraphCovers.Paper04.Macro

/-! The exact one-edge influence and the degree bound on all lifts of K₄. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Heat
open Real Finset Chain
open scoped Classical

def logistic (x : ℝ) := exp x / (1 + exp x)

private theorem odds {k z : ℝ} (hk : 1 ≤ k) (hz : 0 < z) :
    k^2*z/(1+k^2*z) - z/(1+z) ≤ (k-1)/(k+1) := by
  have : 0 < k := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (k*z-1))]

theorem logistic_diff {J x y : ℝ} (hJ : 0 ≤ J) (h : x-y ≤ 4*J) :
    logistic x - logistic y ≤ tanh J := by
  let k := exp (2*J)
  have hk : 1 ≤ k := one_le_exp_iff.mpr (by linarith)
  have eq : tanh J = (k-1)/(k+1) := by
    unfold k
    rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg,two_mul,exp_add]
    field_simp
  have le : exp x ≤ k^2*exp y := by
    unfold k
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    push_cast
    linarith
  rw [eq,logistic,logistic]
  refine (sub_le_sub_right ?_ _).trans (odds hk (exp_pos y))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem telescope {E : Type} (A : Finset E) {a b c : E → ℝ}
    (h : ∀ e, ∀ r : ℝ, logistic (r+a e) - logistic (r+b e) ≤ c e) (r : ℝ) :
    logistic (r+∑ e ∈ A, a e) - logistic (r+∑ e ∈ A, b e) ≤ ∑ e ∈ A, c e := by
  induction A using Finset.induction_on generalizing r with
  | empty => simp
  | @insert e S hn ih =>
    rw [sum_insert hn,sum_insert hn,sum_insert hn,← add_assoc,← add_assoc]
    have step := h e (r + ∑ i ∈ S, a i)
    rw [add_right_comm r _ (a e),add_right_comm r _ (b e)] at step
    linarith [ih (r+b e)]

variable {V E : Type} [DecidableEq V] (G : Graph V E) (J : ℝ)

def diff (s : Spin V) (v : V) (e : E) :=
  J * sign (put s v true (G.src e)) * sign (put s v true (G.dst e)) -
  J * sign (put s v false (G.src e)) * sign (put s v false (G.dst e))

def impact (i v : V) (e : E) : ℝ :=
  (if G.src e = v ∧ G.dst e = i then 1 else 0) +
  (if G.dst e = v ∧ G.src e = i then 1 else 0)

variable {G J}
theorem edge {i : V} {s u : Spin V} (h : Same i s u) (hJ : 0 ≤ J)
    (v : V) (e : E) (r : ℝ) :
    logistic (r+diff G J s v e) - logistic (r+diff G J u v e) ≤ impact G i v e * tanh J := by
  have ne := G.loopless e
  by_cases a : G.src e = v
  · have b : G.dst e ≠ v := fun e' => ne (a.trans e'.symm)
    by_cases b' : G.dst e = i
    · rw [impact,ite_eq_left ⟨a,b'⟩,ite_eq_right (fun h => b h.1),add_zero,one_mul]
      apply logistic_diff hJ
      simp [diff,put,a,b]
      cases h1 : s (G.dst e) <;> cases h2 : u (G.dst e) <;>
        simp [IsingGraphCovers.sign] <;> linarith
    simp [impact,diff,put,a,b,b',h _ b']
  by_cases b : G.dst e = v
  · by_cases a' : G.src e = i
    · rw [impact,ite_eq_right (fun h => a h.1),ite_eq_left ⟨b,a'⟩,zero_add,one_mul]
      apply logistic_diff hJ
      simp [diff,put,b,a]
      cases h1 : s (G.src e) <;> cases h2 : u (G.src e) <;>
        simp [IsingGraphCovers.sign] <;> linarith
    simp [impact,diff,put,b,a,a',h _ a']
  simp [impact,diff,put,a,b]

variable [Fintype E]

def weight (G : Graph V E) (J : ℝ) (s : Spin V) :=
  exp (G.interaction (fun _ => J) s)

theorem odds_eq (G : Graph V E) (J : ℝ) (s : Spin V) (v : V) :
    prob (weight G J) v s = logistic (0+∑ e, diff G J s v e) := by
  have eq : (∑ e, diff G J s v e) =
      G.interaction (fun _ => J) (put s v true) - G.interaction (fun _ => J) (put s v false) := by
    simp [diff,Graph.interaction,sum_sub_distrib]
  rw [zero_add,eq,prob,logistic,exp_sub,total,weight,weight]
  field_simp
  ring

theorem influence_at {i : V} {s u : Spin V} (h : Same i s u) (hJ : 0 ≤ J) (v : V) :
    |prob (weight G J) v s - prob (weight G J) v u| ≤ (∑ e, impact G i v e) * tanh J := by
  rw [odds_eq,odds_eq,sum_mul,abs_sub_le_iff]
  exact ⟨telescope _ (edge h hJ v) _,telescope _ (edge (fun a ha => (h a ha).symm) hJ v) _⟩

open Tetrahedron
variable {m : ℕ}

theorem influence_sum (w : Wiring (Fin 6) m) (i : Fin 4 × Fin m) :
    (∑ v, ∑ e, impact (base.lift w) i v e) = 3 := by
  rw [sum_comm]
  have calcEdge (e) : (∑ v, impact (base.lift w) i v e) =
      (if (base.lift w).dst e = i then (1:ℝ) else 0) +
      (if (base.lift w).src e = i then 1 else 0) := by
    simp only [impact,sum_add_distrib,ite_and]
    simp
  simp_rw [calcEdge]
  obtain ⟨v,j⟩ := i
  have step (e : Fin 6) :
      (∑ k, ((if (base.lift w).dst (e,k) = (v,j) then (1:ℝ) else 0) +
        (if (base.lift w).src (e,k) = (v,j) then 1 else 0))) =
      (if base.dst e = v then (1:ℝ) else 0) + (if base.src e = v then 1 else 0) := by
    simp [Graph.lift,← Equiv.eq_symm_apply,sum_add_distrib,ite_and]
  rw [Fintype.sum_prod_type]
  simp_rw [step]
  fin_cases v <;> norm_num [Fin.sum_univ_succ,base]

theorem cubic_influence (w : Wiring (Fin 6) m) (hJ : 0 ≤ J) :
    Influence (weight (base.lift w) J) (3*tanh J) := by
  intro i s u h
  refine (sum_le_sum (fun v _ => influence_at (G := base.lift w) h hJ v)).trans_eq ?_
  rw [← sum_mul,influence_sum]

/-- Spin mixing holds for every wiring, throughout the strictly contractive
range, with the actual Gibbs probability as target. -/
theorem spin_mixing [NeZero m] (w : Wiring (Fin 6) m) (hJ : 0 ≤ J)
    (ht : 3 * tanh J < 1) {k : ℕ}
    (hk : 4 * (m:ℝ) * log (16 * m) / (1-3*tanh J) ≤ k) :
    let W := weight (base.lift w) J
    Stochastic (kernel W) ∧ Stationary (kernel W) (gibbs W) ∧
      (∀ s, gibbs W s = W s / base.coverZ (couplings J) 0 w) ∧ Mixed (kernel W) (gibbs W) k := by
  let W := weight (base.lift w) J
  have pos (s) : 0 < W s := exp_pos _
  have t : 0 ≤ tanh J := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
      (by norm_num)) (cosh_pos _).le
  have n : N (Fin 4 × Fin m) = 4 * (m:ℝ) := by simp [N]
  refine ⟨stochastic pos,?_,?_,mixed pos (cubic_influence w hJ) (by positivity) ht ?_⟩
  · apply Reversible.stationary (stochastic pos)
    intro s u
    change W s / _ * _ = W u / _ * _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,reversible W s u]
  · intro s
    simp [gibbs,weight,Graph.coverZ,Graph.Z,couplings]
  rw [n,show (4:ℝ)*(4*m) = 16*m by ring]
  exact hk

end IsingGraphCovers.Heat
