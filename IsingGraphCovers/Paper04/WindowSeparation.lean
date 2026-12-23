module
public import IsingGraphCovers.Paper04.InteriorBound

/-! The full lower coefficient of the median displacement from the four-face construction. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ} {q : ℕ → ℝ}

/-- The lower coefficient uses no upper estimate on the residual moment. -/
theorem Endpoint.correction_lower (H : Endpoint J) (j : Jump J x) (ht : 0 < tanh J)
    (hq : Exact J q) {z : ℝ} (hz : z < coefficient J x) :
    ∀ᶠ n in atTop, z < displacement J x q n := by
  have hp := power_pos H.toLaw ht
  have gap := jump_size H.toLaw j
  obtain ⟨C,_,cost⟩ := inner_cost j
  obtain ⟨lim,gpos⟩ := gap_convergence H.toLaw j (inner_lim j)
  obtain ⟨b,limb,bd⟩ := H.toLaw.triangle_lower ht (by linarith [j.small.2] : x < 1)
    (H.location j hq) (inner_lim j)
  have e := (((limb.sub (scale_error hp)).sub
      ((tendsto_const_nhds (x := log 2+C)).div_atTop (scale_top hp))).div lim gap.ne')
  rw [sub_zero,sub_zero] at e
  filter_upwards [cost,gpos,eventually_ge_atTop 1,e.eventually_const_lt hz,bd]
    with n hc hg hn ha hb
  obtain ⟨hr,hb⟩ := hb
  have hh := (inner_bounds j n).1
  have p := scale_pos J n
  have a := (abs_le.mp (layer_balance H.toLaw j hq hn hh hr)).1
  have mass : log (layerMass J n (q n) (inner x n)) ≤ 0 :=
    log_nonpos (eventMass_nonneg ..) (eventMass_le_one ..)
  apply ha.trans_le
  rw [Pi.div_apply,div_le_iff₀ hg]
  apply le_of_mul_le_mul_right _ p
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
  have bt := (le_div_iff₀ p).mp hb
  linarith

theorem Endpoint.shift_exceeds_window (H : Endpoint J) (j : Jump J x)
    (ht : 0 < tanh J) (hq : Exact J q) :
    Tendsto (fun n => size n*(q n-reference J x n)) atTop atTop := by
  obtain ⟨z,hz,lt⟩ := exists_between (coefficient_pos H.toLaw j)
  refine tendsto_atTop_mono' _ ?_ ((scale_top (power_pos H.toLaw ht)).const_mul_atTop hz)
  filter_upwards [H.correction_lower j ht hq lt] with n hn
  exact ((lt_div_iff₀ (scale_pos J n)).mp hn).le

theorem Endpoint.unshifted (H : Endpoint J) (j : Jump J x)
    (ht : 0 < tanh J) (hq : Exact J q) :
    Tendsto (fun n => mass J n (reference J x n)) atTop (𝓝 0) := by
  apply H.left j hq
  refine (tendsto_neg_atTop_atBot.comp (H.shift_exceeds_window j ht hq)).congr fun n => ?_
  simp only [Function.comp_apply]
  ring

end IsingGraphCovers.Tetrahedron
