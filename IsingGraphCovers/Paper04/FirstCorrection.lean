module
public import IsingGraphCovers.Paper04.ResidualCorrection

/-! The median shift from the isolated-triangle estimate at the interior phase. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ} {q : ℕ → ℝ}

theorem coefficient_pos (H : Law J) (j : Jump J x) : 0 < coefficient J x :=
  div_pos (mul_pos (by norm_num) (exp_pos _)) (jump_size H j)

/-- No uniform expansion over all residual sizes is needed. -/
theorem Endpoint.first_correction (H : Endpoint J) (j : Jump J x)
    (ht : 0 < tanh J) (hq : Exact J q) (F : InteriorExpansion J x) :
    Tendsto (displacement J x q) atTop (𝓝 (coefficient J x)) := by
  have hp := power_pos H.toLaw ht
  have gap := jump_size H.toLaw j
  have neg : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨C,_,cost⟩ := inner_cost j
    obtain ⟨r,pos⟩ := F.scaled H j hq (inner_lim j)
    obtain ⟨lim,gpos⟩ := gap_convergence H.toLaw j (inner_lim j)
    have e := (((r.sub (scale_error hp)).sub
      ((tendsto_const_nhds (x := log 2+C)).div_atTop (scale_top hp))).div lim gap.ne')
    rw [sub_zero,sub_zero] at e
    filter_upwards [cost,pos,gpos,eventually_ge_atTop 1,e.eventually_const_lt hz]
      with n hc hr hg hn ha
    have hh := (inner_bounds j n).1
    have p := scale_pos J n
    have a := (abs_le.mp (layer_balance H.toLaw j hq hn hh hr)).1
    have b : log (layerMass J n (q n) (inner x n)) ≤ 0 :=
      log_nonpos (eventMass_nonneg ..) (eventMass_le_one ..)
    apply ha.trans_le
    rw [Pi.div_apply,div_le_iff₀ hg,← sub_div,← sub_div,div_le_iff₀ p]
    linarith
  obtain ⟨h,hh,m⟩ := H.interior_layer j hq
  obtain ⟨r,pos⟩ := F.scaled H j hq hh
  obtain ⟨lim,gpos⟩ := gap_convergence H.toLaw j hh
  have e := ((((r.add (scale_error hp)).add
    ((tendsto_const_nhds (x := log 8)).div_atTop (scale_top hp))).add
      (scale_log hp)).div lim gap.ne')
  rw [add_zero,add_zero,add_zero] at e
  filter_upwards [m,pos,gpos,eventually_ge_atTop 1,e.eventually_lt_const hz]
    with n hm hr hg hn ha
  have p := scale_pos J n
  have a := (abs_le.mp (layer_balance H.toLaw j hq hn hm.1 hr)).2
  have b := log_le_log (by have := size_pos n; positivity) hm.2
  rw [one_div,log_inv,log_mul (by norm_num) (size_pos n).ne'] at b
  have g := mul_nonneg (size_pos n).le (j.optimal _ (share_mem hm.1)).1
  apply lt_of_le_of_lt _ ha
  rw [Pi.div_apply,le_div_iff₀ hg,← add_div,← add_div,← add_div,le_div_iff₀ p]
  linarith

end IsingGraphCovers.Tetrahedron
