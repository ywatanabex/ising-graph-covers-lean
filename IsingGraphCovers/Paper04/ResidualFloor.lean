module
public import IsingGraphCovers.Paper04.FixedTrial

/-! A nonasymptotic lower bound using only one of the four faces. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Finset Residual Faces
variable {m : ℕ} {J q : ℝ}

/-- Two chords with no common fixed point preclude all one-sheet components.
The third chord supplies a disjoint family of triangles. -/
theorem Law.rest_floor (H : Law J) (ht : 0 < tanh J) (hm : 2 ≤ m) (hq : 0 ≤ q) :
    1/2 * (1+(exp (aTri (tanh J)*q)-1)/m)^m ≤ rest J m q := by
  let b := aTri (tanh J)*q
  let f := fun t : Wiring Unit m => exp (b*(fixed t).card)
  let g := fun t : Wiring Three m =>
    exp (q*base.gain (couplings J) 0 (P J) (liftTuple (tree 0) t))
  have a := free_half (D := Fin 2) (by simp) hm
  have l := fixed_trial (show 0 < m by omega) (mul_nonneg (aTri_pos ht).le hq)
  have c : 0 ≤ 1+(exp b-1)/m := add_nonneg one_pos.le (div_nonneg
    (sub_nonneg.mpr (one_le_exp (mul_nonneg (aTri_pos ht).le hq))) (by positivity))
  refine (mul_le_mul a l (pow_nonneg c m) (by linarith)).trans ?_
  rw [rest,Graph.residual_aligned (tree 0)]
  change Residual.mean (free (Fin 2) m) (fun _ => 1) * Residual.mean univ f ≤
    Residual.mean (free Three m) g
  have e : denom (Fintype.card (Fin 2)) m * denom (Fintype.card Unit) m =
      denom (Fintype.card Three) m := by
    rw [denom,denom,denom,← pow_add,show Fintype.card Three = 3 by
      change Fintype.card (Chord (tree 0)) = 3
      rw [chords (tree 0) conn,rank]]
    simp
  rw [Residual.mean,Residual.mean,Residual.mean,div_mul_div_comm,e]
  apply div_le_div_of_nonneg_right _ (denom_pos ..).le
  rw [sum_mul]
  simp_rw [one_mul]
  rw [← sum_product _ _ (fun p : Wiring (Fin 2) m × Wiring Unit m => f p.2)]
  apply sum_le_sum_of_injOn insertTrial trial_injective.injOn
  · intro t ht'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht'
    exact trial_free (mem_product.mp hp).1
  · intro p _
    unfold f b g
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (trial_gain H ht p) hq]
  exact fun _ _ _ => (exp_pos _).le

theorem Law.log_rest_floor (H : Law J) (ht : 0 < tanh J) (hm : 2 ≤ m) (hq : 0 ≤ q) :
    let v := exp (aTri (tanh J)*q)-1
    0 < rest J m q ∧ v/(1+v/m) - log 2 ≤ log (rest J m q) := by
  intro v
  have a : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have b : 0 ≤ v := sub_nonneg.mpr (one_le_exp (mul_nonneg (aTri_pos ht).le hq))
  have c : 0 < 1+v/m := by positivity
  have pos : 0 < 1/2 * (1+v/m)^m := by positivity
  have e := H.rest_floor ht hm hq
  refine ⟨pos.trans_le e,?_⟩
  apply le_trans _ (log_le_log pos e)
  rw [log_mul (by norm_num) (by positivity),log_pow,one_div,log_inv]
  have l := log_le_sub_one_of_pos (inv_pos.mpr c)
  rw [log_inv,← one_div] at l
  have r := (le_div_iff₀ c).mp (le_sub_iff_add_le.mp l)
  rw [sub_le_iff_le_add,add_assoc,add_comm _ (log 2),← add_assoc,neg_add_cancel,zero_add,
    div_le_iff₀ c]
  have h := mul_le_mul_of_nonneg_left r a.le
  field_simp at h ⊢
  linarith

end IsingGraphCovers.Tetrahedron
