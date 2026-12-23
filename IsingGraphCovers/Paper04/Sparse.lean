module
public import IsingGraphCovers.Paper04.CatalogueSum

/-! Summing sparse disjoint witnesses and suppressing dense ones by increasing the tilt by one. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ} [NeZero m] {J q r Y : ℝ}
def U (J : ℝ) (w : Wiring E m) := base.gain (couplings J) 0 (P J) w

def exactSet (t r : ℝ) (s : Finset (Item m)) :=
  univ.filter fun w : Wiring E m => Valid w t s ∧
    (∀ C ∈ shortest (base.lift w) 3, C ⊆ region s) ∧ (m:ℝ)/r ≤ m-s.card

def Tail (m : ℕ) [NeZero m] (J q r Y : ℝ) :=
  ∀ s : Finset (Item m),
    ∑ w ∈ exactSet (tanh J) r s, exp (q*(U J w-charge (tanh J) s)) ≤
      (permits s).card * exp Y

theorem sparse_sum (hr : 0 < r) (b : Tail m J q r Y) :
    ∑ s ∈ (catalogue m).powerset, ∑ w ∈ exactSet (tanh J) r s, exp (q*U J w) ≤
      (Fintype.card (Wiring E m):ℝ) * exp (Y + intensity m (tanh J) q r) := by
  rw [exp_add,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_bound m (tanh J) q hr) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rcases (exactSet (tanh J) r s).eq_empty_or_nonempty with h|⟨u,hu⟩
  · rw [h,sum_empty]
    unfold activity
    positivity
  obtain ⟨v,_,sl⟩ := (mem_filter.mp hu).2
  have p := price v hr sl q
  have t := mul_le_mul_of_nonneg_right (b s) (exp_pos (q*charge (tanh J) s)).le
  rw [sum_mul] at t
  simp_rw [← exp_add,← mul_add,sub_add_cancel] at t
  apply t.trans
  rw [mul_right_comm,mul_right_comm _ (exp Y)]
  exact mul_le_mul_of_nonneg_right p (exp_pos _).le

def penalty (t r : ℝ) := (1-1/r)*aTri t

theorem alternatives (H : Law J) (ht : 0 < tanh J) (w : Wiring E m) (no : ¬base.HasSheet w)
    (r : ℝ) : penalty (tanh J) r * m ≤ U J w ∨
      ∃ s ∈ (catalogue m).powerset, w ∈ exactSet (tanh J) r s := by
  obtain ⟨s,v,cl⟩ := witness no ht
  by_cases h : (m:ℝ)/r ≤ m-s.card
  · exact .inr ⟨s,mem_powerset.mpr v.1,(mem_filter_univ _).mpr ⟨v,cl,h⟩⟩
  left
  have l := Restricted.lower (base.lift w) (region s) ht.le
  rw [v.2.2.2,H.gas,exp_le_exp] at l
  apply le_trans _ ((low s ht (tanh_lt_one J)).trans l)
  have e : (1-1/r)*m ≤ (s.card:ℝ) := by
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  rw [penalty,mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (aTri_pos ht).le

theorem rest_sum (J q : ℝ) (m : ℕ) :
    (Fintype.card (Wiring E m):ℝ) * rest J m q =
      ∑ w : Wiring E m, if ¬base.HasSheet w then exp (q*U J w) else 0 := by
  rw [rest,Graph.residualMoment,Residual.mean,Wiring.count,Nat.cast_pow]
  unfold Residual.denom
  rw [mul_div_cancel₀ _ (by positivity)]
  rfl

theorem split_sum (H : Law J) (ht : 0 < tanh J) (hr : 0 < r) (b : Tail m J q r Y) :
    rest J m q ≤ exp (Y + intensity m (tanh J) q r) +
      exp (-(penalty (tanh J) r * m)) * rest J m (q+1) := by
  have pos : 0 < (Fintype.card (Wiring E m):ℝ) := by rw [Wiring.count]; positivity
  apply le_of_mul_le_mul_left _ pos
  rw [mul_add,rest_sum,mul_left_comm _ (exp _),rest_sum]
  apply le_trans _ (add_le_add_left (sparse_sum hr b) _)
  have eq (s : Finset (Item m)) : (∑ w ∈ exactSet (tanh J) r s, exp (q*U J w)) =
      ∑ w : Wiring E m, if w ∈ exactSet (tanh J) r s then exp (q*U J w) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [eq]
  rw [sum_comm (s := (catalogue m).powerset),mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have nn (s : Finset (Item m)) (_ : s ∈ (catalogue m).powerset) :
      0 ≤ if w ∈ exactSet (tanh J) r s then exp (q*U J w) else 0 := by split <;> positivity
  by_cases no : ¬base.HasSheet w
  · simp only [ite_eq_left no]
    rcases alternatives H ht w no r with h|⟨s,hs,e⟩
    · apply le_add_of_nonneg_of_le (sum_nonneg nn)
      rw [← exp_add,exp_le_exp]
      linarith
    apply le_add_of_le_of_nonneg _ (by positivity)
    simpa only [ite_eq_left e] using single_le_sum nn hs
  simp only [ite_eq_right no,mul_zero,add_zero]
  exact sum_nonneg nn

theorem sparse_estimate (H : Law J) (ht : 0 < tanh J) (hr : 0 < r) (b : Tail m J q r Y)
    (hy : 0 ≤ Y) (dense : log (rest J m (q+1)) ≤ penalty (tanh J) r * m) :
    log (rest J m q) ≤ log 2 + Y + intensity m (tanh J) q r := by
  have l : rest J m (q+1) ≤ exp (penalty (tanh J) r * m) := by
    rcases lt_or_ge 0 (rest J m (q+1)) with e|e
    · exact (log_le_iff_le_exp e).mp dense
    exact e.trans (exp_pos _).le
  have d := mul_le_mul_of_nonneg_left l (exp_pos (-(penalty (tanh J) r * m))).le
  rw [← exp_add,neg_add_cancel,exp_zero] at d
  have i : 0 ≤ intensity m (tanh J) q r := by unfold intensity; positivity
  have u := (split_sum H ht hr b).trans (add_le_add le_rfl
    (d.trans (one_le_exp (add_nonneg hy i))))
  have n : 0 ≤ rest J m q := by
    rw [rest,Graph.residualMoment,Residual.mean]
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> positivity) (Residual.denom_pos ..).le
  rcases n.eq_or_lt with e|e
  · rw [← e,log_zero]
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  rw [log_le_iff_le_exp e,add_assoc,exp_add,exp_log (by norm_num),two_mul]
  exact u

end IsingGraphCovers.Tetrahedron.Inventory
