module
public import IsingGraphCovers.Paper07.CycleBounds

/-! Paper VII, Lemma 2.9. Both conclusions for a tilted uniform permutation. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII.Cycles
open Real Finset Equiv Perm Filter Topology
open scoped Classical

variable {p l : ℝ} {a : ℕ → ℝ}

private theorem logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem negligible {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => log n / (n : ℝ)^b) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hb).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem extra_small (hp : 0 < p) (hp' : p < 1) :
    Tendsto (fun n : ℕ => extra n p / n) atTop (𝓝 0) := by
  have h := sub_pos.mpr (ratio_lt hp hp')
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    ((tendsto_rpow_atTop h).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := (h₁.add (negligible h)).const_mul (exp 1)
  rw [add_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  dsimp [Function.comp_def, extra]
  rw [exp_add, mul_comm (ratio p), ← rpow_def_of_pos hn', Real.rpow_sub hn', Real.rpow_one]
  field_simp

theorem shift_limit (p : ℝ) (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) :
    Tendsto (fun n => shift n p (a n) / log n) atTop (𝓝 (l * A p 1 - 1)) := by
  apply ((hl.mul_const (A p 1)).sub_const 1).congr'
  filter_upwards [logs.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [shift]
  field_simp

theorem loss_small (p : ℝ) (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) :
    Tendsto (fun n => loss n p (a n) / n) atTop (𝓝 0) := by
  have hn := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : Tendsto (fun n : ℕ => log n / (n : ℝ)) atTop (𝓝 0) := by
    simpa using negligible (b := 1) one_pos
  have hu := ((shift_limit p hl).mul hg).abs
  have ht := (((hn.add hu).const_mul 2).add hn).add (hg.const_mul 2)
  simp only [mul_zero, abs_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, logs.eventually (eventually_gt_atTop 0)] with n hn hg'
  simp only [loss, div_mul_div_cancel₀ hg'.ne', abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
  ring

private theorem peak_limit (p : ℝ) (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) :
    Tendsto (fun n => peak n p (a n) / n / log n) atTop (𝓝 (max (l * A p 1 - 1) 0)) := by
  have hc : Tendsto (fun n => center (shift n p (a n)) / log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop logs) ?_ ?_
    · filter_upwards [logs.eventually (eventually_gt_atTop 0)] with n hn
      exact div_nonneg (le_min zero_le_one (exp_pos _).le) hn.le
    · filter_upwards [logs.eventually (eventually_gt_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (min_le_left _ _) hn.le
  have ht := ((shift_limit p hl).max (tendsto_const_nhds (x := (0 : ℝ)))).add hc
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, logs.eventually (eventually_gt_atTop 0)] with n hn hg
  dsimp only [peak, excess]
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0), add_div]
  have hm : Monotone (fun x : ℝ => x / log n) := fun _ _ h => div_le_div_of_nonneg_right h hg.le
  have h' : max (shift n p (a n)) 0 / log n =
      max (shift n p (a n) / log n) (0 / log n) := hm.map_max
  rw [h', zero_div]

theorem log_limit (hp : 0 < p) (hp' : p < 1) (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) :
    Tendsto (fun n => log (Z n p (a n)) / log n.factorial) atTop
      (𝓝 (max (l * A p 1 - 1) 0)) := by
  have hi := (peak_limit p hl).add ((extra_small hp hp').div_atTop logs)
  have lo := (peak_limit p hl).sub ((loss_small p hl).div_atTop logs)
  rw [add_zero] at hi
  rw [sub_zero] at lo
  have hz : Tendsto (fun n => log (Z n p (a n)) / n / log n) atTop
      (𝓝 (max (l * A p 1 - 1) 0)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · filter_upwards [eventually_ge_atTop 2, logs.eventually (eventually_gt_atTop 0), ha] with n hn hg ha'
      rw [← sub_div, ← sub_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (log_Z_bounds hp hp' ha' hn).1 (by positivity)) hg.le
    · filter_upwards [eventually_ge_atTop 2, logs.eventually (eventually_gt_atTop 0), ha] with n hn hg ha'
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (log_Z_bounds hp hp' ha' hn).2 (by positivity)) hg.le
  have hf := (factorial_shift.div_atTop logs).add_const 1
  rw [zero_add] at hf
  have ht := hz.div hf one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0, logs.eventually (eventually_gt_atTop 0)] with n hn hg
  rw [Pi.div_apply, sub_div, div_self hg.ne', sub_add_cancel, div_div_div_cancel_right₀ hg.ne',
    div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

theorem weight_eq {n : ℕ} (σ : Perm (Fin n)) (p a : ℝ) :
    exp (logWeight n p a σ.cycleType) =
      exp (a * A p 1) ^ #{i | σ i = i} *
        ∏ j ∈ σ.cycleType.toFinset, exp (a * A p j) ^ σ.cycleType.count j := by
  simp only [logWeight, fixed_card, exp_add, exp_sum, exp_natCast_mul]

/-- Uniform expectation restricted to a set of cycle types. -/
def meanOn (n : ℕ) (p a : ℝ) (S : Finset Shape) :=
  (∑ σ : Perm (Fin n) with σ.cycleType ∈ S, exp (logWeight n p a σ.cycleType)) /
    (n.factorial : ℝ)

def mean (n : ℕ) (p a : ℝ) :=
  (∑ σ : Perm (Fin n), exp (logWeight n p a σ.cycleType)) / (n.factorial : ℝ)

theorem mean_eq (n : ℕ) (p a : ℝ) : mean n p a = Z n p a := by
  have h := expectation n p a (types n) (Subset.refl _)
  have hm (σ : Perm (Fin n)) : σ.cycleType ∈ types n := mem_image_of_mem _ (mem_univ σ)
  simpa only [hm, filter_true, mean, Z] using h

/-- The actual event on permutations, using the number of fixed points
and the number of cycles of length at least two. -/
theorem bad_iff {n : ℕ} (hn : 0 < n) (p a ε : ℝ) (σ : Perm (Fin n)) :
    σ.cycleType ∈ bad n p a ε ↔
      ε ≤ |(#{i | σ i = i} : ℝ) / n - min 1 (exp (a * A p 1) / n)| ∨
      ε ≤ (σ.cycleType.card : ℝ) / n := by
  have hm : σ.cycleType ∈ types n := mem_image_of_mem _ (mem_univ σ)
  rw [bad, mem_filter, and_iff_right hm, fixed_card, center, shift, exp_sub,
    exp_log (by positivity), le_div_iff₀ (by positivity : 0 < (n:ℝ))]

theorem tail_limit (hp : 0 < p) (hp' : p < 1) (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, meanOn n p (a n) (bad n p (a n) ε) / mean n p (a n) ≤
      exp (-(min (ε^2/2) ε / 2) * n) := by
  have h := (extra_small hp hp').add (loss_small p hl)
  rw [add_zero] at h
  have hpos : 0 < min (ε^2/2) ε / 2 := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos), eventually_ge_atTop 2, ha] with n hs hn ha'
  rw [meanOn, expectation n p (a n) (bad n p (a n) ε) (filter_subset _ _), mean_eq]
  refine (tail_bound hp hp' ha' hn he).trans (exp_le_exp.mpr ?_)
  rw [← add_div, div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at hs
  linarith

/-- Lemma 2.9, with an explicit exponential rate for both tails. -/
theorem lemma29 (hp : 0 < p) (hp' : p < 1) (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hl : Tendsto (fun n => a n / log n) atTop (𝓝 l)) :
    Tendsto (fun n => log (mean n p (a n)) / log n.factorial) atTop
        (𝓝 (max (l * A p 1 - 1) 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        meanOn n p (a n) (bad n p (a n) ε) / mean n p (a n) ≤
          exp (-(min (ε^2/2) ε / 2) * n) := by
  simp_rw [mean_eq]
  exact ⟨log_limit hp hp' ha hl, fun _ he => by
    simpa only [mean_eq] using tail_limit hp hp' ha hl he⟩

/-- Joint error for the fixed-point fraction and the total cycle density. -/
def windowBad (n : ℕ) (x ε : ℝ) := (types n).filter fun s =>
  ε ≤ |fixed n s / (n : ℝ) - x| ∨ ε ≤ |((fixed n s : ℝ) + s.card) / n - x|

theorem total_cycles {n : ℕ} (σ : Perm (Fin n)) :
    fixed n σ.cycleType + σ.cycleType.card = σ.partition.parts.card := by
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate,
    Fintype.card_fin, fixed, sum_cycleType, add_comm]

/-- The tilted permutation in the last window. Reduction of the graph
cover to this permutation is a separate hypothesis in applications. -/
theorem last_window (hp : 0 < p) (hp' : p < 1)
    (hs : Tendsto (fun n => shift n p (a n)) atTop (𝓝 l)) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      meanOn n p (a n) (windowBad n (center l) ε) / mean n p (a n) ≤ exp (-c * n) := by
  have ha : ∀ᶠ n in atTop, 0 ≤ a n := by
    filter_upwards [hs.eventually_const_lt (show l-1 < l by linarith),
      logs.eventually (eventually_gt_atTop (1-l))] with n hn hg
    exact nonneg_of_mul_nonneg_left (b := A p 1)
      (by unfold shift at hn; linarith) (A_pos hp 1)
  have hl : Tendsto (fun n => a n / log n) atTop (𝓝 (1 / A p 1)) := by
    have h := ((hs.div_atTop logs).add_const 1).div_const (A p 1)
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [logs.eventually (eventually_gt_atTop 0)] with n hn
    dsimp only [shift]
    field_simp [(A_pos hp 1).ne']
    ring
  have hc : Tendsto (fun n => center (shift n p (a n))) atTop (𝓝 (center l)) :=
    tendsto_const_nhds.min hs.rexp
  have hε : 0 < ε / 3 := by positivity
  refine ⟨min ((ε/3)^2/2) (ε/3) / 2, by positivity, ?_⟩
  filter_upwards [tail_limit hp hp' ha hl hε, Metric.tendsto_nhds.mp hc _ hε,
    eventually_gt_atTop 0] with n ht h hn
  rw [Real.dist_eq] at h
  have hsub : windowBad n (center l) ε ⊆ bad n p (a n) (ε/3) := by
    intro s hmem
    obtain ⟨hm,hbad⟩ := mem_filter.mp hmem
    refine mem_filter.mpr ⟨hm,?_⟩
    by_contra! hh
    have hl := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr hh.2
    have hz : 0 ≤ (s.card:ℝ) / n := by positivity
    have hd := abs_lt.mp hh.1
    have he' := abs_lt.mp h
    rcases hbad with h'|h'
    · exact h'.not_gt (abs_lt.mpr (by constructor <;> linarith only [hd,he',he]))
    · rw [add_div] at h'
      exact h'.not_gt (abs_lt.mpr (by constructor <;> linarith only [hd,he',hl,hz]))
  apply le_trans _ ht
  have hnz : 0 ≤ mean n p (a n) := div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le)
    (by positivity)
  unfold meanOn
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hnz
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => (exp_pos _).le)
  exact fun _ hσ => mem_filter.mpr ⟨mem_univ _, hsub (mem_filter.mp hσ).2⟩

/-- The factorial normalization selects the fraction exp(-1). -/
theorem factorial_window (hp : 0 < p) (hp' : p < 1) {ε : ℝ} (he : 0 < ε) :
    let q := fun n : ℕ => log n.factorial / n / A p 1
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      meanOn n p (q n) (windowBad n (exp (-1)) ε) / mean n p (q n) ≤ exp (-c * n) := by
  have hs : Tendsto (fun n : ℕ => shift n p (log n.factorial / n / A p 1)) atTop (𝓝 (-1)) := by
    simpa only [shift, div_mul_cancel₀ _ (A_pos hp 1).ne'] using factorial_shift
  simpa only [center, min_eq_right (exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num))] using
    last_window hp hp' hs he

end IsingGraphCovers.PaperVII.Cycles
