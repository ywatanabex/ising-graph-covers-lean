module
public import IsingGraphCovers.Paper01.BondLaw

/-! Exact finite Fortuin–Kasteleyn expansion, also with spin restrictions.
A direct insertion injection bounds the probability of simultaneous closure. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold.Bond
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : ℝ)

omit [DecidableEq E] in
theorem expansion (P : Spin V → Prop) :
    ∑ s : Spin V with P s, term G J h s = ∑ A : Finset E, factor J A * volume G h A P := by
  let u (s : Spin V) (e : E) := if s (G.src e) = s (G.dst e) then exp (2*J e)-1 else 0
  have iden (s : Spin V) :
      term G J h s = exp (-2 * ∑ e, J e) * (∏ e, (1 + u s e)) * field h s := by
    have pair (e : E) : 1 + u s e = exp
        (J e * sign (s (G.src e)) * sign (s (G.dst e)) + J e) := by
      unfold u
      cases s (G.src e) <;> cases s (G.dst e) <;>
        simp [sign,two_mul]
    simp_rw [pair]
    rw [term,field,← exp_sum,← exp_sum,← exp_add,← exp_add,exp_eq_exp,
      sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Graph.interaction,ground]
    ring
  have prod (s : Spin V) (A : Finset E) :
      ∏ e ∈ A, u s e = if agree G A s then ∏ e ∈ A, (exp (2*J e)-1) else 0 := by
    split
    next hA => exact prod_congr rfl fun e he => ite_eq_left (hA e he)
    next hA =>
      unfold agree at hA
      push Not at hA
      obtain ⟨e,he,ne⟩ := hA
      exact prod_eq_zero he (ite_eq_right ne)
  simp only [iden,Finset.prod_one_add,Finset.powerset_univ,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [volume,Finset.mul_sum,sum_filter,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod]
  by_cases a : P s <;> by_cases b : agree G A s <;> simp [a,b,factor,Finset.mul_sum]

omit [DecidableEq E] in
theorem total : (∑ A : Finset E, mass G J h A) =
    exp (log (G.Z J (fun _ => h)) - ground G J h) := by
  simpa only [mass,filter_true] using
    ((normalized G J h).trans (by simpa only [filter_true] using expansion G J h (fun _ => True))).symm

omit [DecidableEq E] in
theorem mass_nn (hj : ∀ e, 0 ≤ J e) (A : Finset E) : 0 ≤ mass G J h A :=
  mul_nonneg (factor_nn J hj _) (nn ..)

theorem insert_bound {L : ℝ} (hl : 0 ≤ L) (hj : ∀ e, L+1 ≤ J e)
    {e : E} {A : Finset E} (he : e ∉ A) :
    mass G J h A ≤ exp (-L)*mass G J h (insert e A) := by
  have hj' (e) : 0 ≤ J e := by linarith [hj e]
  have bound : 2 ≤ exp (-L)*(exp (2*J e)-1) := by
    rw [mul_sub,mul_one,← exp_add]
    linarith [add_one_le_exp (-L+2*J e),exp_le_one_iff.mpr (neg_nonpos.mpr hl),hj e]
  have eq : factor J (insert e A) = (exp (2*J e)-1)*factor J A := by
    rw [factor,prod_insert he,factor,mul_left_comm]
  unfold mass
  rw [eq]
  have a := factor_nn J hj' A
  have b := nn G h (insert e A) (fun _ => True)
  linarith [mul_le_mul_of_nonneg_left (opening G h A e) a,
    mul_le_mul_of_nonneg_right bound (mul_nonneg a b)]

theorem closed {L : ℝ} (hl : 0 ≤ L) (hj : ∀ e, L+1 ≤ J e) (S : Finset E) :
    ∑ A : Finset E with Disjoint A S, mass G J h A ≤
      exp (-L*S.card) * exp (log (G.Z J (fun _ => h)) - ground G J h) := by
  rw [← total]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [card_insert_of_notMem he,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
      add_comm (-L*S.card),exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun A => insert e A) ?_ ?_ ?_ ?_
    · intro A ha B hb h
      have ne : ∀ X ∈ univ.filter (fun X : Finset E => Disjoint X (insert e S)), e ∉ X :=
        fun X hx => fun hX => Finset.disjoint_left.mp (mem_filter.mp hx).2 hX (mem_insert_self ..)
      simpa [ne A ha,ne B hb] using congrArg (fun X : Finset E => X.erase e) h
    · intro X hx
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨Finset.mem_univ _,Finset.disjoint_insert_left.mpr
        ⟨he,(mem_filter.mp ha).2.mono_right (Finset.subset_insert ..)⟩⟩
    · intro A ha
      exact insert_bound G J h hl hj (fun hx =>
        Finset.disjoint_left.mp (mem_filter.mp ha).2 hx (mem_insert_self ..))
    exact fun _ _ _ => mul_nonneg (exp_pos _).le (mass_nn G J h (fun e => by linarith [hj e]) _)

end IsingGraphCovers.Cold.Bond
