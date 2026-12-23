module
public import IsingGraphCovers.Paper03.Exponents

/-! The defect penalty in (4.1). Extension and edit estimates enter
pointwise. The exponential comparison and the limit are proved here. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Reading
open Finset Filter Real Topology Cycles
open scoped Classical

theorem domination {c L : ℝ} {b : ℕ} (h : c+b < L) :
    ∀ᶠ m : ℕ in atTop, (b:ℝ)*log m + (c-L)*speed m/m ≤ log (1/2) := by
  have hp : 0 < L-c-b := by linarith
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((L-c-log (1/2))/(L-c-b))),eventually_gt_atTop 0] with m hm p
  have a := (div_le_iff₀ hp).mp (show _ ≤ log m from hm)
  have u : 0 < (m:ℝ) := by positivity
  rw [← le_sub_iff_add_le',div_le_iff₀ u]
  unfold speed
  linarith [mul_le_mul_of_nonneg_right a u.le,
    mul_le_mul_of_nonneg_left (Residual.factorial_gap m).1
      (show 0 ≤ L-c by linarith [Nat.cast_nonneg (α := ℝ) b])]

theorem one_fibre {U : Type} [Fintype U] {m b : ℕ} {X c L : ℝ} (Y : U → ℝ) (k : U → ℕ)
    (hm : 0 < m) (good : ∃ u, k u = 0 ∧ Y u = X)
    (move : ∀ u, Y u ≤ X + c * k u / m)
    (size : ∀ j, #{u | k u = j} ≤ m^(b*j))
    (dom : (b:ℝ)*log m + (c-L)*speed m/m ≤ log (1/2)) :
    let Z := ∑ u, exp (speed m * (Y u - L*k u/m))
    exp (speed m * X) ≤ Z ∧ Z ≤ 2 * exp (speed m * X) := by
  dsimp only
  constructor
  · obtain ⟨u,hu,e⟩ := good
    apply le_trans _ (single_le_sum (f := fun u => exp (speed m * (Y u - L*k u/m)))
      (fun _ _ => (exp_pos _).le) (mem_univ u))
    simp [hu,e]
  let D := univ.image k
  rw [← sum_fiberwise_of_maps_to (t := D) (g := k) (fun _ h => mem_image_of_mem k h)]
  apply le_trans (b := ∑ j ∈ D, (1/2:ℝ)^j * exp (speed m * X))
  · apply sum_le_sum
    intro j _
    let z := speed m * (X + c*j/m - L*j/m)
    have one (u) (hu : u ∈ univ.filter (fun u => k u = j)) :
        exp (speed m * (Y u - L*k u/m)) ≤ exp z := by
      have a := move u
      rw [(mem_filter.mp hu).2] at a ⊢
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub a le_rfl) (speed_nonneg m))
    apply (sum_le_card_nsmul _ _ _ one).trans
    rw [nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (size j)) (exp_pos z).le)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),Nat.cast_pow,log_pow,log_pow,log_exp,log_exp,
      Nat.cast_mul]
    unfold z
    simp only [div_eq_mul_inv] at dom ⊢
    linarith [mul_le_mul_of_nonneg_right dom (Nat.cast_nonneg (α := ℝ) j)]
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum D (by intros; positivity)).trans
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

abbrev Tuples (r m : ℕ) := Wiring (Fin r) m

theorem reading_limit {r q b : ℕ} {c L : ℝ} (h : c+b < L)
    (X : ∀ m, Tuples r m → ℝ)
    (Y : ∀ m, Tuples r m → Tuples q m → ℝ) (k : ∀ m, Tuples r m → Tuples q m → ℕ)
    (good : ∀ m, 0 < m → ∀ x, ∃ u, k m x u = 0 ∧ Y m x u = X m x)
    (move : ∀ m, 0 < m → ∀ x u, Y m x u ≤ X m x + c*k m x u/m)
    (size : ∀ m, 0 < m → ∀ x j, #{u | k m x u = j} ≤ m^(b*j)) :
    Tendsto (fun m =>
      log ((∑ x, ∑ u, exp (speed m * (Y m x u - L*k m x u/m))) / (m.factorial:ℝ)^(r+q)) /
        speed m -
      log ((∑ x, exp (speed m * X m x)) / (m.factorial:ℝ)^r) / speed m)
      atTop (𝓝 (-(q:ℝ))) := by
  let A (m : ℕ) := ∑ x, exp (speed m * X m x)
  let B (m : ℕ) := ∑ x, ∑ u, exp (speed m * (Y m x u - L*k m x u/m))
  have pa (m) : 0 < A m := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have pb (m) : 0 < B m := sum_pos (fun _ _ =>
    sum_pos (fun _ _ => exp_pos _) univ_nonempty) univ_nonempty
  have z : Tendsto (fun m => (log (B m) - log (A m)) / speed m) atTop (𝓝 0) := by
    apply Coding.linear (log 2)
    filter_upwards [domination h,eventually_gt_atTop 0] with m dm hm
    have e (x) := one_fibre (Y m x) (k m x) hm (good m hm x) (move m hm x) (size m hm x) dm
    have lo : A m ≤ B m := sum_le_sum (fun x _ => (e x).1)
    have hi : B m ≤ 2*A m := by
      unfold A
      rw [mul_sum]
      exact sum_le_sum (fun x _ => (e x).2)
    have t := log_le_log (pb m) hi
    rw [log_mul (by norm_num) (pa m).ne'] at t
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (pa m) lo))]
    exact (sub_le_iff_le_add.mpr t).trans (le_mul_of_one_le_right
      (log_nonneg (by norm_num)) (by exact_mod_cast hm))
  have t := z.sub_const (q:ℝ)
  rw [zero_sub] at t
  apply t.congr'
  filter_upwards [Coding.speed_pos] with m hm
  rw [log_div (pb m).ne' (by positivity),log_div (pa m).ne' (by positivity),log_pow,log_pow,
    Nat.cast_add]
  change (log (B m) - log (A m)) / speed m - q =
    (log (B m) - (r+(q:ℝ))*speed m) / speed m - (log (A m) - r*speed m) / speed m
  field_simp
  ring

end IsingGraphCovers.Reading
