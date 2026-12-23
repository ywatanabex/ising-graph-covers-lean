module
public import IsingGraphCovers.Paper04.Exact

/-! The cost of leaving h residual sheets. Their own logarithmic order
provides a uniform exponential bound before the change to the full order. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Filter Ensemble Residual
open scoped Classical Topology
variable {J B q : ℝ} {h n : ℕ}

def scale (J : ℝ) (h : ℕ) := 3/gain J * log h

theorem Law.rest_scale (H : Law J) :
    ∃ C > (0:ℝ), ∀ h : ℕ, 0 < h → rest J h (scale J h) ≤ exp (C*h) := by
  obtain ⟨ε,δ,b,he,hd,hb,up⟩ := H.residual
  rw [rank,H.cost,Nat.cast_ofNat] at up
  obtain ⟨N,hN⟩ := eventually_atTop.1 up
  let f := fun k => |log (rest J k (scale J k))|
  let C := b + ∑ k ∈ Finset.range N, f k
  have cb : b ≤ C := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have pos := hb.trans_le cb
  refine ⟨C,pos,fun k hk => ?_⟩
  have ge : (1:ℝ) ≤ k := by exact_mod_cast hk
  by_cases hp : 0 < rest J k (scale J k)
  · rw [← log_le_log_iff hp (exp_pos _),log_exp]
    apply (le_abs_self _).trans
    by_cases h : N ≤ k
    · have ha := H.count.ha
      have t := log_natCast_nonneg k
      have law := hN k h (scale J k) ⟨by unfold scale; positivity,
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) t⟩
      refine law.2.trans (mul_le_mul cb ?_ (by positivity) pos.le)
      simpa using rpow_le_rpow_of_exponent_le ge (show 1-δ ≤ 1 by linarith)
    have sm := Finset.single_le_sum (f := f) (fun i _ => abs_nonneg _)
      (Finset.mem_range.mpr (lt_of_not_ge h))
    exact sm.trans ((le_add_of_nonneg_left hb.le).trans (le_mul_of_one_le_right pos.le ge))
  exact (le_of_not_gt hp).trans (exp_pos _).le

private theorem shift_bound {a u v L l : ℝ} (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (cap : v ≤ u * (5/8*a)) (hl : l ≤ L) (hb : 0 ≤ B) (hq : 3*L-B ≤ q*a) :
    -q * (a*u) + q*v ≤ u*(-3*l - (9/8)*(L-l) + B) + (3/a*l)*v := by
  let z := v/a
  have vz : v = a*z := (mul_div_cancel₀ _ ha.ne').symm
  have z0 : 0 ≤ z := div_nonneg hv ha.le
  have z1 : z ≤ u*(5/8) := (div_le_iff₀ ha).mpr (cap.trans_eq (by ring))
  rw [vz,show 3/a*l*(a*z) = 3*l*z by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hq (show 0 ≤ u-z by linarith),
    mul_le_mul_of_nonneg_left z1 (sub_nonneg.mpr hl),mul_nonneg hb z0]

theorem Endpoint.penalty (H : Endpoint J) (hh : 0 < h) (hm : h ≤ n+1)
    (hb : 0 ≤ B) (hq : 3*log (size n)-B ≤ q*gain J) :
    exp (-q * (gain J*h)) * rest J h q ≤
    exp ((h:ℝ)*(-3*log h - (9/8)*(log (size n)-log h) + B)) * rest J h (scale J h) := by
  have hl : log (h:ℝ) ≤ log (size n) := log_le_log (by positivity) (by
    unfold size; exact_mod_cast hm)
  let T := tree 0
  rw [rest,rest,Graph.residual_aligned T,Graph.residual_aligned T,
    Residual.mean,Residual.mean,← mul_div_assoc,← mul_div_assoc,Finset.mul_sum,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun t ht => ?_) (denom_pos ..).le
  have no := (Graph.no_sheet_iff T t).mpr (Finset.mem_filter.mp ht).2
  have nn := (units_mem _ _ T _ H.count.unit h t).1
  have ha : 0 < base.excess (couplings J) 0 (P J) := H.cost.symm ▸ H.count.ha
  have nv := (le_div_iff₀ ha).mp nn
  rw [zero_mul] at nv
  rw [← exp_add,← exp_add,exp_le_exp]
  exact shift_bound H.count.ha (Nat.cast_nonneg h) nv (H.cap _ no) hl hb hq

private theorem combinatorial (hh : 0 < h) (n : ℕ) :
    ((n+1).choose h:ℝ) * denom 3 h ≤ exp ((h:ℝ) * (log (size n) + 2*log h)) := by
  have hp := size_pos n
  rw [exp_natCast_mul,exp_add,exp_log hp,two_mul,exp_add,exp_log (by positivity : (0:ℝ) < h)]
  rw [mul_pow,mul_pow,denom,size]
  have c : (n+1).choose h * h.factorial ≤ (n+1)^h := by
    rw [Nat.mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow ..
  have u := Nat.factorial_le_pow h
  have r := Nat.mul_le_mul c (Nat.mul_le_mul u u)
  rw [show (n+1).choose h * h.factorial * (h.factorial*h.factorial) =
    (n+1).choose h * h.factorial^3 by ring] at r
  exact_mod_cast r

/-- The bound is uniform in all orders above the lower edge, including orders
far beyond the critical window. -/
theorem Endpoint.layer_bound (H : Endpoint J) (hb : 0 ≤ B) :
    ∃ K > (0:ℝ), ∀ n q, 3*log (size n)-B ≤ q * gain J → ∀ h : ℕ, 0 < h → h ≤ n+1 →
      (covers J n).eventMass q (layer n h) ≤
        exp ((h:ℝ)*(K + (log h-log (size n))/8)) := by
  obtain ⟨C,hc,restBound⟩ := H.toLaw.rest_scale
  refine ⟨B+C,by positivity,fun n q hq h hh hm => ?_⟩
  have u := H.penalty hh hm hb hq
  have r := u.trans (mul_le_mul_of_nonneg_left (restBound h hh) (exp_pos _).le)
  have v := (mul_le_mul_of_nonneg_left r
    (mul_nonneg (Nat.cast_nonneg ((n+1).choose h)) (denom_pos 3 h).le)).trans
      (mul_le_mul_of_nonneg_right (combinatorial hh n) (by positivity))
  rw [H.toLaw.layer_formula q hm,← H.toLaw.mass_eq]
  refine (mul_le_mul_of_nonneg_left v (H.toLaw.mass_pos n q).le).trans ?_
  refine (mul_le_of_le_one_left (by positivity)
    ((covers J n).eventMass_le_one q (complete n))).trans ?_
  rw [← exp_add,← exp_add]
  apply le_of_eq
  congr 1
  ring

end IsingGraphCovers.Tetrahedron
