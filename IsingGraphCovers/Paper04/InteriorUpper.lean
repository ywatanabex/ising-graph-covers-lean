module
public import IsingGraphCovers.Paper04.TriangleScale

/-! The sharp upper coefficient for all covers, including moving residual sizes. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ → ℕ} {q : ℕ → ℝ} {J x r : ℝ}

theorem dense (H : Law J) (ht : 0 < tanh J) (hr : 1 < r) (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun n => q n/log (m n:ℝ)) atTop (𝓝 (3/gain J))) :
    ∀ᶠ n in atTop, log (rest J (m n) (q n+1)) ≤ penalty (tanh J) r * m n := by
  obtain ⟨ε,δ,C,he,hd,_,est⟩ := H.residual
  have ha := H.count.ha
  have pos : 0 < penalty (tanh J) r :=
    mul_pos (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hr)).mpr hr)) (aTri_pos ht)
  have top : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have lg := tendsto_log_atTop.comp top
  have u := hq.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop lg)
  rw [add_zero] at u
  have l := ((tendsto_rpow_atTop hd).comp top).inv_tendsto_atTop.const_mul C
  rw [mul_zero] at l
  filter_upwards [hm.eventually est,lg.eventually (eventually_gt_atTop 0),
    top.eventually (eventually_gt_atTop 0),l.eventually_le_const pos,
    u.eventually_le_const (lt_add_of_pos_right (3/gain J) he),
    hq.eventually_const_le (by positivity : 0 < 3/gain J)] with n h t h₀ a b c
  change 0 < log (m n:ℝ) at t
  change q n/log (m n:ℝ) + 1/log (m n:ℝ) ≤ 3/gain J + ε at b
  rw [← add_div,div_le_iff₀ t] at b
  have q0 := (le_div_iff₀ t).mp c
  rw [rank,H.cost,Nat.cast_ofNat] at h
  have e := (h (q n+1) ⟨by linarith,b⟩).2
  apply (le_abs_self _).trans (e.trans ?_)
  change C * ((m n:ℝ)^δ)⁻¹ ≤ _ at a
  rw [sub_eq_add_neg,rpow_add h₀,rpow_one,rpow_neg h₀.le,mul_left_comm,mul_comm (penalty _ _)]
  exact mul_le_mul_of_nonneg_left a h₀.le

theorem Light.sparse (h : Light J) (H : Law J) (hr : 1 < r) (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun n => q n/log (m n:ℝ)) atTop (𝓝 (3/gain J))) :
    ∀ᶠ n in atTop, log (rest J (m n) (q n)) ≤ log 2 + overheadCost J*(m n:ℝ)^(7/10:ℝ) +
      intensity (m n) (tanh J) (q n) r := by
  have ha := H.count.ha
  have ht := h.small.pos
  have tri := aTri_pos ht
  have hl : 3/gain J < slope J := by
    rw [slope,div_lt_div_iff₀ ha tri,one_mul]
    exact aK4_gt_three_aTri ht (tanh_lt_one J)
  have lg : Tendsto (fun n => log (m n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hm.eventually (h.tail H),hm.eventually (eventually_gt_atTop 0),
    lg.eventually (eventually_gt_atTop 0),dense H ht hr hm hq,hq.eventually_le_const hl,
    hq.eventually_const_le (by positivity : 0 < 3/gain J)] with n tail hp t d b a
  let _ : NeZero (m n) := ⟨hp.ne'⟩
  have aq : 0 ≤ q n := by have := (le_div_iff₀ t).mp a; linarith
  have y := tail (q n) ⟨aq,(div_le_iff₀ t).mp b⟩ r
  exact sparse_estimate H ht (by linarith) y (by unfold overheadCost slope; positivity) d

theorem Light.upper (h : Light J) (H : Law J) (hm : Tendsto m atTop atTop)
    (hq : Tendsto (fun n => q n/log (m n:ℝ)) atTop (𝓝 (3/gain J))) {z : ℝ} (hz : 4 < z) :
    ∀ᶠ n in atTop, log (rest J (m n) (q n)) / exp (aTri (tanh J)*q n) < z := by
  have nb : ∀ᶠ r : ℝ in 𝓝 1, 4*r^3 < z :=
    (show Continuous (fun r : ℝ => 4*r^3) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hz))
  obtain ⟨d,hd,bd⟩ := Metric.mem_nhds_iff.mp nb
  let a := 1+d/2
  have gt : 1 < a := by unfold a; linarith
  have small : 4*a^3 < z := bd (show a ∈ Metric.ball (1:ℝ) d by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr gt)]
    unfold a; linarith)
  filter_upwards [h.sparse H gt hm hq,(h.normalized H hm hq a).eventually_lt_const small]
    with n u l
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right u (exp_pos _).le) l

theorem Light.interior (h : Light J) (H : Law J) (hx : x < 1) : InteriorUpper J x := by
  intro q m hu hh z hz
  obtain ⟨hm,hq⟩ := scales J hx hu hh
  exact h.upper H hm hq hz

end IsingGraphCovers.Tetrahedron.Inventory
