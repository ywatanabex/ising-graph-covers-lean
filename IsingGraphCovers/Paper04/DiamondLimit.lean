module
public import IsingGraphCovers.Paper04.DiamondGrid

/-! Laplace limit of the six-colour count, stable under subexponential losses. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset
variable {c : ℕ → ℝ} {b : ℝ} {r : ℕ → (E → ℕ) → ℝ}

def partition (c : ℕ → ℝ) (r : ℕ → (E → ℕ) → ℝ) (n : ℕ) :=
  ∑ d ∈ grid n, exp (ticket n (c n) d) * r n d

structure Remainder (r : ℕ → (E → ℕ) → ℝ) : Prop where
  nonneg : ∀ n d, 0 ≤ r n d
  upper : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ d ∈ grid n, r n d ≤ exp (size n*ε)
  lower : ∀ x ∈ Set.Ioo (0:ℝ) 1, ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      exp (-(size n*ε)) ≤ r n (round n x)

theorem Remainder.floor (h : Remainder r) (hc : Tendsto c atTop (𝓝 b)) {z : ℝ}
    (hz : z < maximum b) : ∀ᶠ n in atTop, exp (size n*z) ≤ partition c r n := by
  obtain ⟨ε,hε,g⟩ : ∃ ε > (0:ℝ), z+2*ε < maximum b :=
    ⟨(maximum b-z)/3,by linarith,by linarith⟩
  have hx := response_mem b
  filter_upwards [h.lower _ hx ε hε,error_small hε,(ideal hc).eventually_const_lt g]
    with n low err hn
  obtain ⟨hd,_,_,eq⟩ := rounded (Set.Ioo_subset_Icc_self hx) n
  have a := (abs_le.mp (ticket_error (in_grid.mp hd) (c n))).1
  rw [eq,constant] at a
  refine le_trans ?_ (single_le_sum (s := grid n)
    (f := fun v => exp (ticket n (c n) v) * r n v)
    (fun v _ => mul_nonneg (exp_pos _).le (h.nonneg n v)) hd)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (exp_pos (ticket n (c n) (round n (response b)))).le)
  rw [← exp_add,exp_le_exp]
  linarith [mul_lt_mul_of_pos_left hn (size_pos n)]

theorem Remainder.ceiling (h : Remainder r) (hc : Tendsto c atTop (𝓝 b)) {z : ℝ}
    (hz : maximum b < z) : ∀ᶠ n in atTop, partition c r n ≤ exp (size n*z) := by
  obtain ⟨ε,hε,g⟩ : ∃ ε > (0:ℝ), maximum b < z-3*ε :=
    ⟨(z-maximum b)/4,by linarith,by linarith⟩
  have lim := (maximum_analytic b).continuousAt.tendsto.comp hc
  filter_upwards [h.upper ε hε,error_small hε,price hε,lim.eventually_lt_const g]
    with n up err m hn
  have one (d) (hd : d ∈ grid n) :
      exp (ticket n (c n) d) * r n d ≤ exp (size n*(z-ε)) := by
    have a := (abs_le.mp (ticket_error (in_grid.mp hd) (c n))).2
    have mem := total_mem (in_grid.mp hd)
    have f := balanced (c := c n) mem.2
      (fun i => show 0 ≤ fractions n d i from div_nonneg (by positivity) (size_pos n).le)
      (sum_frac n d)
    have k : score (c n) (total n d) ≤ maximum (c n) := by
      by_cases e : total n d = response (c n)
      · rw [e]; exact le_rfl
      exact (unique_maximum _ mem e).le
    refine (mul_le_mul_of_nonneg_left (up d hd) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [mul_lt_mul_of_pos_left ((f.trans k).trans_lt hn) (size_pos n)]
  apply (sum_le_sum one).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

theorem limit (h : Remainder r) (hc : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun n => log (partition c r n) / size n) atTop (𝓝 (maximum b)) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨u,hzu,hu⟩ := exists_between hz
    filter_upwards [h.floor hc hu] with n hn
    apply hzu.trans_le
    rw [le_div_iff₀ (size_pos n),mul_comm,← exp_le_exp,exp_log ((exp_pos _).trans_le hn)]
    exact hn
  obtain ⟨u,hu,hzu⟩ := exists_between hz
  filter_upwards [h.ceiling hc hu,h.floor hc (sub_one_lt (maximum b))] with n hn hl
  apply lt_of_le_of_lt _ hzu
  rw [div_le_iff₀ (size_pos n),mul_comm,← exp_le_exp,exp_log ((exp_pos _).trans_le hl)]
  exact hn

/-- The factorial sum itself needs no asymptotic input. -/
theorem prescription_limit (hc : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun n => log (∑ d ∈ grid n, exp (ticket n (c n) d)) / size n)
      atTop (𝓝 (maximum b)) := by
  have h : Remainder (fun _ _ => 1) :=
    ⟨fun _ _ => zero_le_one,fun _ he => Eventually.of_forall fun n _ _ =>
      one_le_exp (mul_pos (size_pos n) he).le,
      fun _ _ _ he => Eventually.of_forall fun n =>
        exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos (size_pos n) he).le)⟩
  simpa only [partition,mul_one] using limit h hc

end IsingGraphCovers.Tetrahedron.Diamond
