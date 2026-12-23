module

public import IsingGraphCovers.Paper05.Allocation

/-! Paper V, Example 6.9. Integer allocations and positive eigenvectors. -/
public section
noncomputable section
open Finset Filter Topology
namespace IsingGraphCovers.PaperV.Switch

abbrev Edge36 := Fin 36

/-- Give the remaining units to distinct edges with a nonzero fractional part. -/
theorem round_counts {r : ℕ} {a : Edge36 → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hs : ∑ e, a e = r) :
    ∃ b : Edge36 → ℕ, ∑ e, b e = r ∧ ∀ e, |(b e : ℝ) - a e| < 1 := by
  classical
  let f := fun e => ⌊a e⌋₊
  let s := univ.filter fun e => (f e : ℝ) < a e
  have hlo (e) : (f e : ℝ) ≤ a e := Nat.floor_le (ha e)
  have hhi (e) : a e < (f e : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ : ∑ e, f e ≤ r := by
    have h := (sum_le_sum (s := univ) fun e _ => hlo e).trans hs.le
    exact_mod_cast h
  have h₂ : r ≤ ∑ e, f e + s.card := by
    have h : (r : ℝ) ≤ ∑ e, ((f e : ℝ) + if (f e : ℝ) < a e then 1 else 0) := by
      rw [← hs]
      apply sum_le_sum
      intro e _
      split
      · exact (hhi e).le
      · simp_all only [not_lt, add_zero]
    rw [sum_add_distrib, sum_boole] at h
    exact_mod_cast h
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show r - ∑ e, f e ≤ s.card by omega)
  refine ⟨fun e => f e + if e ∈ t then 1 else 0, ?_, fun e => ?_⟩
  · rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id, hc]
    omega
  · have := hhi e
    by_cases he : e ∈ t
    · have h : (f e : ℝ) < a e := (mem_filter.mp (ht he)).2
      simp only [ite_eq_left he, Nat.cast_add, Nat.cast_one, abs_lt]
      constructor <;> linarith
    · simp only [ite_eq_right he, add_zero, abs_lt]
      constructor <;> linarith [hlo e]

theorem round_proportions (r : ℕ) {p : Edge36 → ℝ} (hp : ∀ e, 0 ≤ p e)
    (hs : ∑ e, p e = 1) :
    ∃ b : Edge36 → ℕ, ∑ e, b e = r ∧ ∀ e, |(b e : ℝ) - r * p e| < 1 :=
  round_counts (fun e => mul_nonneg (Nat.cast_nonneg r) (hp e))
    (by rw [← mul_sum, hs, mul_one])

@[expose] def switchWeight (N : ℕ) (x : ℝ) : ℝ := 1 - 48 * x / N

theorem weight_error {N : ℕ} {x y : ℝ} (h : |x - y| < 1) :
    |switchWeight N x - switchWeight N y| ≤ 48 / (N : ℝ) := by
  rw [show switchWeight N x - switchWeight N y = -(48 / (N : ℝ)) * (x-y) by
    unfold switchWeight; ring, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 48 / (N : ℝ))]
  exact mul_le_of_le_one_right (by positivity) h.le

theorem weight_lower {N r : ℕ} (hN : 0 < N) (hr : 96 * r ≤ N)
    {a : Edge36 → ℝ} (ha : ∀ e, 0 ≤ a e) (hs : ∑ e, a e = r) (e : Edge36) :
    1/2 ≤ switchWeight N (a e) := by
  have h := (single_le_sum (f := a) (fun i _ => ha i) (mem_univ e)).trans hs.le
  have h' : 96 * (r : ℝ) ≤ N := by exact_mod_cast hr
  unfold switchWeight
  rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < (N : ℝ))]
  linarith

variable {D : Type} {next : D → Fin 5 → D} {edge : D → Edge36}

/-- `next i` enumerates the five allowed continuations of directed edge `i`.
The weight belongs to the arriving edge. No irreducibility is needed. -/
@[expose] def PositiveRoot (next : D → Fin 5 → D) (edge : D → Edge36)
    (w : Edge36 → ℝ) (μ : ℝ) : Prop :=
  ∃ x : D → ℝ, (∀ i, 0 < x i) ∧
    ∀ i, μ * x i = ∑ k, w (edge (next i k)) * x (next i k)

variable [Fintype D] [Nonempty D] {u v : Edge36 → ℝ} {μ ν : ℝ}

theorem PositiveRoot.lower (h : PositiveRoot next edge u μ) (hu : ∀ e, 1/2 ≤ u e) :
    5/2 ≤ μ := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨i, _, hi⟩ := exists_min_image univ x univ_nonempty
  apply le_of_mul_le_mul_right _ (hx i)
  rw [he]
  calc
    _ = ∑ _ : Fin 5, (1/2 : ℝ) * x i := by simp; ring
    _ ≤ _ := sum_le_sum fun k _ =>
      mul_le_mul (hu _) (hi _ (mem_univ _)) (hx i).le (by linarith [hu (edge (next i k))])

/-- Compare at a maximum of x/y; swapping the two vectors uses its minimum. -/
theorem PositiveRoot.compare (h : PositiveRoot next edge u μ)
    (h' : PositiveRoot next edge v ν) (hu : ∀ e, 0 ≤ u e)
    {c : ℝ} (hc : ∀ e, u e ≤ c * v e) : μ ≤ c * ν := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨y, hy, hf⟩ := h'
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => x j / y j) univ_nonempty
  apply le_of_mul_le_mul_right _ (mul_pos (hx i) (hy i))
  rw [← mul_assoc, he, show c * ν * (x i * y i) = c * (ν * y i) * x i by ring,
    hf, sum_mul, mul_sum, sum_mul]
  apply sum_le_sum
  intro k _
  let j := next i k
  have hj := (div_le_div_iff₀ (hy j) (hy i)).mp (hi j (mem_univ _))
  calc
    _ = u (edge j) * (x j * y i) := mul_assoc _ _ _
    _ ≤ c * v (edge j) * (x i * y j) :=
      mul_le_mul (hc _) hj (mul_pos (hx j) (hy i)).le ((hu _).trans (hc _))
    _ = c * (v (edge j) * y j) * x i := by ring

theorem PositiveRoot.inverse_bound (h : PositiveRoot next edge u μ)
    (h' : PositiveRoot next edge v ν) (hu : ∀ e, 1/2 ≤ u e) (hv : ∀ e, 1/2 ≤ v e)
    {δ : ℝ} (hd : 0 ≤ δ) (he : ∀ e, |u e - v e| ≤ δ) :
    |ν⁻¹ - μ⁻¹| ≤ 2 * δ := by
  have aux {a b : Edge36 → ℝ} {α β : ℝ} (p : PositiveRoot next edge a α)
      (q : PositiveRoot next edge b β) (ha : ∀ e, 1/2 ≤ a e) (hb : ∀ e, 1/2 ≤ b e)
      (hab : ∀ e, a e - b e ≤ δ) : β⁻¹ - α⁻¹ ≤ 2 * δ := by
    have hα := p.lower ha
    have hβ := q.lower hb
    have ha' : 0 < α := by linarith
    have hb' : 0 < β := by linarith
    have hc : α ≤ (1 + 2 * δ) * β := p.compare q (fun e => by linarith [ha e])
      (fun e => by nlinarith [hab e, hb e])
    rw [← one_div, ← one_div, div_sub_div _ _ hb'.ne' ha'.ne',
      div_le_iff₀ (mul_pos hb' ha')]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ α by linarith)
      (show 0 ≤ 2 * δ * β by positivity)]
  exact abs_sub_le_iff.mpr ⟨aux h h' hu hv (fun e => (le_abs_self _).trans (he e)),
    aux h' h hv hu (fun e => (abs_sub_le_iff.mp (he e)).2)⟩

/-- `t` and `t'` are the continuous and integer critical points. -/
@[expose] def RoundedPair (next : D → Fin 5 → D) (edge : D → Edge36) (N r : ℕ) (t t' : ℝ) : Prop :=
  ∃ (a : Edge36 → ℝ) (b : Edge36 → ℕ) (μ ν : ℝ),
    (∀ e, 0 ≤ a e) ∧ (∑ e, a e = r) ∧ (∑ e, b e = r) ∧
    (∀ e, |(b e : ℝ) - a e| < 1) ∧
    PositiveRoot next edge (fun e => switchWeight N (a e)) μ ∧
    PositiveRoot next edge (fun e => switchWeight N (b e)) ν ∧ t = μ⁻¹ ∧ t' = ν⁻¹

theorem RoundedPair.bound {N r : ℕ} {t t' : ℝ} (h : RoundedPair next edge N r t t')
    (hN : 0 < N) (hr : 96 * r ≤ N) : |t' - t| ≤ 96 / (N : ℝ) := by
  obtain ⟨a,b,μ,ν,ha,hs,hb,he,p,q,rfl,rfl⟩ := h
  have hb' : ∑ e, (b e : ℝ) = r := by exact_mod_cast hb
  rw [show 96 / (N : ℝ) = 2 * (48 / (N : ℝ)) by ring]
  exact p.inverse_bound q (weight_lower hN hr ha hs)
    (weight_lower hN hr (fun e => Nat.cast_nonneg (b e)) hb') (by positivity)
    (fun e => by rw [abs_sub_comm]; exact weight_error (he e))

variable {r : ℕ → ℕ} {t t' : ℕ → ℝ}

private theorem small_counts (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < n ∧ 96 * r n ≤ n := by
  filter_upwards [eventually_gt_atTop 0, hr.eventually_lt_const
    (show (0 : ℝ) < 1/96 by norm_num)] with n hn h
  have hd := (div_lt_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))).mp h
  have : 96 * (r n : ℝ) ≤ n := by linarith
  exact ⟨hn, by exact_mod_cast this⟩

theorem rounding_negligible (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, RoundedPair next edge n (r n) (t n) (t' n)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (t' n - t n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ => 96 / Real.sqrt n) ?_
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [small_counts hr, hp] with n hn h
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt n * (96 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (h.bound hn.1 hn.2) (Real.sqrt_nonneg _)
    _ = _ := by
      have h₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.1
      apply (eq_div_iff (Real.sqrt_pos_of_pos h₀).ne').mpr
      field_simp
      rw [Real.sq_sqrt h₀.le]

/-- The continuous critical point tends to 1/5 by comparison with unit weights. -/
theorem continuous_center_limit (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, RoundedPair next edge n (r n) (t n) (t' n)) :
    Tendsto t atTop (𝓝 (1/5)) := by
  have hc : PositiveRoot next edge (fun _ => 1) 5 := by
    exact ⟨fun _ => 1, fun _ => one_pos, fun i => by simp⟩
  have hl := hr.const_mul 96
  rw [mul_zero] at hl
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ hl
  filter_upwards [small_counts hr, hp] with n hn h
  obtain ⟨a,b,μ,ν,ha,hs,_,_,p,_,ht,_⟩ := h
  rw [Real.norm_eq_abs, ht, one_div, show (96 : ℝ) * (r n / (n : ℝ)) =
    2 * (48 * r n / (n : ℝ)) by ring]
  apply hc.inverse_bound p (fun _ => by norm_num) (weight_lower hn.1 hn.2 ha hs)
    (by positivity)
  intro e
  have he := (single_le_sum (f := a) (fun i _ => ha i) (mem_univ e)).trans hs.le
  rw [switchWeight, sub_sub_cancel, abs_of_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (ha e)) (Nat.cast_nonneg n))]
  gcongr

theorem rounded_window_iff {s : ℕ → ℝ}
    (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, RoundedPair next edge n (r n) (t n) (t' n))
    (hs : Tendsto s atTop (𝓝 0)) (hne : ∀ᶠ n in atTop, s n ≠ 0)
    (he : ∀ᶠ n in atTop, P (s n) fixed (5*t n) = 0) :
    Tendsto (fun n : ℕ => Real.sqrt n * (t' n - (1+s n)/5)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => Real.sqrt n * (s n)^3) atTop (𝓝 0) := by
  simpa only [add_sub_cancel] using window_iff (scale := fun n : ℕ => Real.sqrt n)
    (err := fun n => t' n - t n) hs (continuous_center_limit hr hp) hne he
    (rounding_negligible hr hp)

end IsingGraphCovers.PaperV.Switch
