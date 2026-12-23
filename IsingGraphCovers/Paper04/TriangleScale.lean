module
public import IsingGraphCovers.Paper04.Light

/-! At the critical slope for all covers, only isolated triangles contribute to the leading upper bound. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ → ℕ} {q : ℕ → ℝ} {J x : ℝ}

theorem negligible (hm : Tendsto m atTop atTop) {θ v a : ℝ}
    (hq : Tendsto (fun n => q n / log (m n:ℝ)) atTop (𝓝 θ)) (neg : v + a*θ < 0) :
    Tendsto (fun n => (m n:ℝ)^v * exp (a*q n)) atTop (𝓝 0) := by
  have top : Tendsto (fun n => log (m n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  have t := tendsto_exp_atBot.comp (top.atTop_mul_neg neg ((hq.const_mul a).const_add v))
  refine t.congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 0),hm.eventually (eventually_gt_atTop 0)]
    with n ln mn
  simp only [Function.comp_apply,rpow_def_of_pos (show 0 < (m n:ℝ) by positivity),← exp_add]
  congr 1
  field_simp

theorem scales (J : ℝ) (hx : x < 1)
    (hu : Tendsto (fun n => q n-reference J x n) atTop (𝓝 0))
    (hh : Tendsto (fun n => share n (m n)) atTop (𝓝 x)) :
    Tendsto m atTop atTop ∧ Tendsto (fun n => q n/log (m n:ℝ)) atTop (𝓝 (3/gain J)) := by
  have f : Tendsto (fun n => (m n:ℝ)/size n) atTop (𝓝 (1-x)) := by
    simpa [share] using hh.const_sub 1
  have pos := sub_pos.mpr hx
  have big : Tendsto (fun n => (m n:ℝ)) atTop atTop := by
    refine (size_atTop.atTop_mul_pos pos f).congr fun n => ?_
    exact mul_div_cancel₀ _ (size_pos n).ne'
  have lt := tendsto_log_atTop.comp big
  refine ⟨tendsto_natCast_atTop_iff.mp big,?_⟩
  have a := ((hu.add_const (offset J x)).sub
    ((f.log pos.ne').const_mul (3/gain J))).div_atTop lt
  have t := a.const_add (3/gain J)
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [big.eventually (eventually_gt_atTop 0),lt.eventually (eventually_gt_atTop 0)]
    with n hn hl
  change (0:ℝ) < log (m n:ℝ) at hl
  simp only [Function.comp_apply,log_div hn.ne' (size_pos n).ne',reference,offset]
  field_simp
  ring

theorem Light.normalized (h : Light J) (H : Law J) (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun n => q n/log (m n:ℝ)) atTop (𝓝 (3/gain J))) (r : ℝ) :
    Tendsto (fun n => (log 2 + overheadCost J*(m n:ℝ)^(7/10:ℝ) +
      intensity (m n) (tanh J) (q n) r) / exp (aTri (tanh J)*q n))
      atTop (𝓝 (4*r^3)) := by
  have ha := H.count.ha
  have room := h.room
  unfold power at room
  have low := negligible hm (v := 7/10) (a := -aTri (tanh J)) hq (by
    rw [neg_mul,← mul_div_assoc,mul_comm (aTri _)]
    linarith)
  have zero := negligible hm (v := 0) (a := -aTri (tanh J)) hq (by
    simp only [zero_add,neg_mul]
    exact neg_neg_of_pos (mul_pos (aTri_pos h.small.pos) (by positivity)))
  have gap : -1+(aDia (tanh J)-aTri (tanh J))*(3/gain J) < 0 := by
    rw [← mul_div_assoc]
    have u := three_aDia_lt_aK4_add h.small.pos (tanh_lt_one J).ne
    have y : (aDia (tanh J)-aTri (tanh J))*3/gain J < 1 := by
      rw [div_lt_iff₀ ha]
      unfold gain
      linarith
    linarith
  have dia := negligible hm hq gap
  have e := ((zero.const_mul (log 2)).add (low.const_mul (overheadCost J))).add
    ((dia.const_mul (6*r^5)).const_add (4*r^3))
  simp only [mul_zero,add_zero,zero_add] at e
  refine e.congr fun n => ?_
  simp only [intensity,rpow_zero,rpow_neg_one,one_mul,neg_mul,exp_neg,sub_mul,exp_sub]
  field_simp

end IsingGraphCovers.Tetrahedron.Inventory
