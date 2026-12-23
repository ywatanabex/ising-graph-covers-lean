module
public import IsingGraphCovers.Paper04.Packing

/-! Exact conditioning on the diamond vector in a labelled connected cover. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits
variable {J : ℝ} {n : ℕ}

abbrev Ω (n : ℕ) := base.ConnectedWiring (n+1)
abbrev model (J : ℝ) (n : ℕ) := base.connectedCovers (couplings J) 0 (n+1)

def cell (n : ℕ) (d : E → ℕ) := univ.filter fun w : Ω n => profile w.val = d

def residue (J : ℝ) (n : ℕ) (w : Ω n) :=
  base.gain (couplings J) 0 (P J) w.val - value J*count (profile w.val)

def ratio (J : ℝ) (n : ℕ) (q : ℝ) (d : E → ℕ) :=
  (∑ w ∈ cell n d, (model J n).prob 0 w * exp (q * residue J n w)) /
    exp (ticket n (-(2*log (size n))) d)

theorem ratio_nonneg (J : ℝ) (n : ℕ) (q : ℝ) (d : E → ℕ) : 0 ≤ ratio J n q d := by
  let _inst := Surfaces.connected_states conn rank_ge n
  exact div_nonneg (sum_nonneg fun w _ =>
    mul_nonneg ((model J n).prob_pos 0 w).le (exp_pos _).le) (exp_pos _).le

theorem ratio_mono (H : Law J) (ht : 0 < tanh J) (hn : 1 ≤ n) {q u : ℝ}
    (hu : q ≤ u) (d : E → ℕ) : ratio J n q d ≤ ratio J n u d := by
  let _inst := Surfaces.connected_states conn rank_ge n
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  refine sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu ?_)) ((model J n).prob_pos 0 w).le)
  exact sub_nonneg.mpr (floor H ht (connected_no_section conn rank_ge (by omega : 1 < n+1)
    w.property))

def order (J : ℝ) (n : ℕ) (y : ℝ) := 2/value J * log (size n) + y

def observe (J t : ℝ) (n : ℕ) (w : Ω n) :=
  (count (profile w.val):ℝ) + t * residue J n w

theorem cell_sum (ha : 0 < value J) (n : ℕ) (y t k : ℝ) (d : E → ℕ) :
    exp (ticket n (value J*y+k) d) * ratio J n (order J n (y+k*t)) d =
    ∑ w ∈ cell n d, (model J n).prob 0 w *
      exp (order J n y * base.gain (couplings J) 0 (P J) w.val + k * observe J t n w) := by
  rw [ratio,← mul_div_assoc,div_eq_iff (exp_pos _).ne',mul_sum,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [mul_left_comm,mul_assoc,← exp_add,← exp_add]
  congr 2
  have e : order J n y * value J = 2*log (size n)+value J*y := by
    unfold order; field_simp
  rw [show order J n (y+k*t) = order J n y+k*t by unfold order; ring,
    observe,residue,(mem_filter.mp hw).2]
  simp only [ticket]
  linear_combination -(count d:ℝ)*e

theorem decomposition (ha : 0 < value J) (hn : 1 ≤ n) (y : ℝ) :
    (model J n).centered (P J) (order J n y) =
    log (∑ d ∈ grid n, exp (ticket n (value J*y) d) * ratio J n (order J n y) d) := by
  let _inst := Surfaces.connected_states conn rank_ge n
  have mem (w : Ω n) (_ : w ∈ univ) : profile w.val ∈ grid n :=
    in_grid.mpr (budget (connected_no_section conn rank_ge (by omega : 1 < n+1) w.property))
  let A := model J n
  let q := order J n y
  have w := fun d => cell_sum ha n y 0 0 d
  simp only [zero_mul,add_zero] at w
  rw [sum_congr rfl (fun d _ => w d)]
  simp only [cell]
  rw [sum_fiberwise_of_maps_to mem]
  have e : (∑ w : Ω n, A.prob 0 w * exp (q*base.gain (couplings J) 0 (P J) w.val)) =
      A.total q * exp (-(q*size n*P J)) / (Fintype.card (Ω n):ℝ) := by
    rw [Ensemble.total,sum_mul,Finset.sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [Ensemble.prob_zero,div_mul_eq_mul_div,one_mul,Ensemble.weight,← exp_add]
    congr 2
    rw [Graph.gain]
    change _ = q*log (base.coverZ (couplings J) 0 w.val) + _
    unfold size
    ring
  rw [e,centered,Ensemble.moment,
    log_div (mul_pos (A.total_pos q) (exp_pos _)).ne' (by positivity),
    log_div (A.total_pos q).ne' (by positivity),
    log_mul (A.total_pos q).ne' (exp_pos _).ne',log_exp]
  change log (A.total q) - log (Fintype.card (Ω n):ℝ) - q*size n*P J = _
  ring

end IsingGraphCovers.Tetrahedron.Diamond
