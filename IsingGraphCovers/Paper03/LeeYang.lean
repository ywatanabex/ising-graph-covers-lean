module

public import IsingGraphCovers.Common.Ising
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The field variable z = exp(2h). Normalize by the all-minus spin weight. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Polynomial
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def plus (s : Spin V) := (Finset.univ.filter fun v => s v = true).card

def cutWeight (J : E → ℝ) (s : Spin V) : ℝ :=
  ∑ e, if s (G.src e) = s (G.dst e) then 0 else J e

omit [Fintype V] in
theorem interaction_cut (J : E → ℝ) (s : Spin V) :
    G.interaction J s = (∑ e, J e) - 2 * G.cutWeight J s := by
  unfold interaction cutWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases s (G.src e) <;> cases s (G.dst e) <;> simp [sign] <;> ring

theorem field_plus (h : ℝ) (s : Spin V) :
    (∑ v, h * sign (s v)) = (plus s : ℝ) * (2*h) - (Fintype.card V : ℝ) * h := by
  have one (v : V) : h * sign (s v) = (if s v = true then (1 : ℝ) else 0) * (2*h) - h := by
    cases s v <;> simp [sign]
    ring
  simp_rw [one]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole]
  simp [plus]

variable [DecidableEq V]

def activity (J : E → ℝ) : ℂ[X] :=
  ∑ s : Spin V, C (↑(exp (-2 * G.cutWeight J s)) : ℂ) * X ^ plus s

def fieldZeros (J : E → ℝ) : Multiset ℂ := (G.activity J).roots

/-- Real-field evaluation joins the zeros and pressure conventions. -/
theorem eval_activity (J : E → ℝ) (h : ℝ) :
    (G.activity J).eval (↑(exp (2*h)) : ℂ) =
    ↑(exp ((Fintype.card V : ℝ) * h - ∑ e, J e) * G.Z J (fun _ => h)) := by
  unfold activity Z
  rw [Polynomial.eval_finsetSum, Finset.mul_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, G.interaction_cut, field_plus]
  congr 2
  ring

theorem activity_ne_zero (J : E → ℝ) : G.activity J ≠ 0 := by
  intro h
  have he := G.eval_activity J 0
  rw [h, eval_zero] at he
  exact (Complex.ofReal_ne_zero.mpr (mul_pos (exp_pos _) (G.Z_pos J (fun _ => 0))).ne') he.symm

/-- Only the constant spin configuration contributes at either endpoint. -/
theorem activity_endpoint (J : E → ℝ) (b : Bool) :
    (G.activity J).coeff (if b then Fintype.card V else 0) = 1 := by
  rw [activity, finsetSum_coeff, Finset.sum_eq_single_of_mem (fun _ => b) (Finset.mem_univ _)]
  · cases b <;> simp [plus, cutWeight]
  · intro s _ hne
    rw [coeff_C_mul_X_pow, ite_eq_right]
    intro he
    apply hne
    funext v
    cases b
    · have h : plus s = 0 := he.symm
      exact Bool.eq_false_iff.mpr (Finset.card_filter_eq_zero_iff.mp h v (Finset.mem_univ _))
    · have h : plus s = (Finset.univ : Finset V).card := he.symm
      exact Finset.card_filter_eq_iff.mp h v (Finset.mem_univ _)

theorem activity_degree (J : E → ℝ) : (G.activity J).natDegree = Fintype.card V := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_sum_le_of_forall_le _ _ (fun s _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Finset.card_le_univ _))
  · exact (G.activity_endpoint J true).trans_ne one_ne_zero

/-- Zero counts include multiplicity. No restriction on the signs of the
couplings, and no use of the circle theorem. -/
theorem fieldZeros_card (J : E → ℝ) : (G.fieldZeros J).card = Fintype.card V :=
  IsAlgClosed.card_roots_eq_natDegree.trans (G.activity_degree J)

theorem fieldZeros_ne_zero (J : E → ℝ) {z : ℂ} (hz : z ∈ G.fieldZeros J) : z ≠ 0 := by
  rintro rfl
  have h := (Polynomial.mem_roots (G.activity_ne_zero J)).mp hz
  rw [IsRoot, ← coeff_zero_eq_eval_zero] at h
  exact one_ne_zero ((G.activity_endpoint J false).symm.trans h)

def zeroMean [Nonempty V] (J : E → ℝ) (f : ℂ → ℝ) :=
  ((G.fieldZeros J).map f).sum / Fintype.card V

@[simp] theorem zeroMean_one [Nonempty V] (J : E → ℝ) : G.zeroMean J (fun _ => 1) = 1 := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [zeroMean, fieldZeros_card, h]

end IsingGraphCovers.Graph
