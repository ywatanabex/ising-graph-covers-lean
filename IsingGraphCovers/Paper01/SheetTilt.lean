module
public import IsingGraphCovers.Paper01.FreeTail

/-! A finite comparison on the original labelled space. All constants from
the fixed sheets cancel separately on every exact fixed set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set Ensemble
open scoped Topology Classical

open Residual Faces
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {pB : ℝ} {n : ℕ}

private theorem mul_mean {D : Type} [Fintype D] {m : ℕ}
    (A : Finset (Wiring D m)) (c : ℝ) (f : Wiring D m → ℝ) :
    mean A (fun t => c * f t) = c * mean A f := by
  simp only [mean,← Finset.mul_sum,mul_div_assoc]

theorem sheet_tilt (T : RootedTree G) (ha : 0 < G.excess J h pB) (q δ C : ℝ)
    (tail : ∀ m ≤ n+1,
      mean (free (Chord T) m) (fun t =>
        if δ ≤ |units J h T pB m t / size n| then
          exp (q*G.excess J h pB * units J h T pB m t) else 0) ≤
        C * Residual.moment (units J h T pB) m (q*G.excess J h pB)) :
    (G.allCovers J h (n+1)).eventMass q (Finset.univ.filter fun w =>
      δ ≤ |G.normalized J h pB n w - G.sheetFraction n w|) ≤ C := by
  let P := fun w => δ ≤ |G.normalized J h pB n w - G.sheetFraction n w|
  let A := G.allCovers J h (n+1)
  let f := fun w => if P w then A.prob q w else 0
  let b := fun w => C * A.prob q w
  have rel (w) (g) : A.prob q (G.relabel w g) = A.prob q w := by
    simp only [A,prob,Ensemble.weight,allCovers,coverZ_relabel]
  suffices H : mean Finset.univ f ≤ mean Finset.univ b by
    have r := (div_le_div_iff_of_pos_right (denom_pos ..)).mp H
    simp only [b,← Finset.mul_sum,sum_prob,mul_one] at r
    rw [eventMass,Finset.sum_filter]
    exact r
  rw [align_invariant T f (by
    intro w g
    simp only [f,P,normalized,sheetFraction,sheet_relabel,coverZ_relabel,rel]
    split <;> simp_all only [ite_true,ite_false]),
    align_invariant T b (by intro w g; simp only [b,rel])]
  apply compare_fibers
  intro S
  let m := n+1-S.card
  have hm : S.card + m = n+1 := Nat.add_sub_of_le (by simpa using S.card_le_univ)
  let c := exp (q * (S.card * log (G.Z J h) + m*pB)) / A.total q
  let e := fun t => liftTuple T (extend (complement S) t)
  let W := fun t => exp (q * G.excess J h pB * units J h T pB m t)
  let L := fun t => if δ ≤ |units J h T pB m t / size n| then W t else 0
  have wgt (t) : A.prob q (e t) = c * W t := by
    change exp (q * log (G.coverZ J h (e t))) / A.total q = _
    unfold e c W
    rw [lift_extend,split_Z,log_mul (pow_ne_zero _ (G.Z_pos ..).ne')
      (G.coverZ_pos ..).ne',log_pow,div_mul_eq_mul_div,← exp_add]
    congr 2
    unfold units
    field_simp
    ring
  have pred (t) (ht : t ∈ free (Chord T) m) :
      P (e t) ↔ δ ≤ |units J h T pB m t / size n| := by
    unfold P e sheetFraction
    rw [← units_ratio,units_extend J h T pB ha _ _ hm,
      sheet_tuple,(exact_set ..).mpr ht,add_div,add_sub_cancel_left]
  have h1 := mul_le_mul_of_nonneg_left (tail m (Nat.sub_le ..))
    (show 0 ≤ c from (div_pos (exp_pos _) (A.total_pos q)).le)
  apply le_trans (b := mean (free (Chord T) m) (fun t => c * L t))
  · apply mean_mono
    intro t ht
    change (if P (e t) then A.prob q (e t) else 0) ≤ _
    rw [wgt]
    unfold L
    by_cases H : P (e t)
    · rw [ite_eq_left H,ite_eq_left ((pred t ht).mp H)]
    rw [ite_eq_right H,ite_eq_right (mt (pred t ht).mpr H),mul_zero]
  rw [mul_mean]
  refine h1.trans ?_
  change c * (C * mean (free (Chord T) m) W) ≤
    mean (free (Chord T) m) (fun t => C * A.prob q (e t))
  simp_rw [wgt]
  rw [mul_mean,mul_mean,mul_left_comm]

end IsingGraphCovers.Graph
