module
public import IsingGraphCovers.Paper04.ConnectedWindow

/-! Exponential concentration from the same two local estimates as the pressure limit. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits
variable {J y : ℝ} {v : ℕ → ℝ}

private theorem tilt_identity (J q : ℝ) (n : ℕ) (w : Ω n) :
    (model J n).prob q w * exp ((model J n).centered (P J) q) =
    (model J n).prob 0 w * exp (q * base.gain (couplings J) 0 (P J) w.val) := by
  let _inst := Surfaces.connected_states conn rank_ge n
  let A := model J n
  have pos := A.total_pos q
  have e : 0 < A.moment q := div_pos pos (by positivity)
  rw [prob_zero,centered,exp_sub,exp_log e,Ensemble.moment,prob,Ensemble.weight,Graph.gain,
    mul_sub,← mul_assoc q,exp_sub]
  change exp (q*log (A.Z w))/A.total q * (A.total q / _ / _) =
    _ * (exp (q*log (A.Z w)) / _)
  field_simp

def tail (J t k z : ℝ) (n : ℕ) :=
  univ.filter (fun w : Ω n => z ≤ k * (observe J t n w / size n))

private theorem tilted_bound {n : ℕ} (hn : 1 ≤ n) (ha : 0 < value J) (t k z : ℝ) :
    let q := order J n (v n)
    (model J n).eventMass q (tail J t k z n) *
        exp ((model J n).centered (P J) q + size n*z) ≤
      partition (fun i => value J*v i+k) (fun i => ratio J i (order J i (v i+k*t))) n := by
  intro q
  let _inst := Surfaces.connected_states conn rank_ge n
  have mem (w : Ω n) (_ : w ∈ univ) : profile w.val ∈ grid n :=
    in_grid.mpr (budget (connected_no_section conn rank_ge (by omega : 1 < n+1) w.property))
  rw [partition,sum_congr rfl (fun d _ => cell_sum ha n (v n) t k d)]
  simp only [cell]
  rw [sum_fiberwise_of_maps_to mem,eventMass,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (tail J t k z n)) fun w _ _ =>
    mul_nonneg ((model J n).prob_pos 0 w).le (exp_pos _).le)
  apply sum_le_sum
  intro w hw
  rw [exp_add,← mul_assoc,tilt_identity,exp_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((model J n).prob_pos ..).le
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply exp_le_exp.mpr
  have h := (mem_filter.mp hw).2
  rw [← mul_div_assoc,le_div_iff₀ (size_pos n),mul_comm z] at h
  exact h

theorem small_tail (H : Law J) (ht : 0 < tanh J) (bound : LocalBounds J)
    (hv : Tendsto v atTop (𝓝 y)) (t k z : ℝ)
    (hz : maximum (value J*y+k) < maximum (value J*y)+z) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, (model J n).eventMass (order J n (v n)) (tail J t k z n)
      ≤ exp (size n*(-d)) := by
  obtain ⟨a,ha,hb⟩ := exists_between hz
  obtain ⟨d,hd,he⟩ := exists_between (sub_pos.mpr hb)
  have upper := (window_remainder H ht bound (hv.add_const (k*t))).ceiling
    ((hv.const_mul (value J)).add_const k) ha
  have lower := (variational H ht bound hv).eventually_const_lt
    (show a+d-z < maximum (value J*y) by linarith)
  refine ⟨d,hd,?_⟩
  filter_upwards [upper,lower,eventually_ge_atTop 1] with n hn hl h1
  have h := (tilted_bound (v := v) h1 (aDia_pos ht : 0 < value J) t k z).trans hn
  apply le_of_mul_le_mul_right (h.trans ?_) (exp_pos _)
  rw [← exp_add,exp_le_exp]
  linarith [(lt_div_iff₀ (size_pos n)).mp hl]

end IsingGraphCovers.Tetrahedron.Diamond
