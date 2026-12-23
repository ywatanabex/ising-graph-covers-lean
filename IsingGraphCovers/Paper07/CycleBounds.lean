module
public import IsingGraphCovers.Paper07.Cycles

/-! A uniform finite-size estimate for Lemma 2.9. Removing the excess
above log n per point keeps the longer cycles sublinear at every tilt. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII.Cycles
open Real Finset
open scoped Classical

def shift (n : ℕ) (p a : ℝ) := a * A p 1 - log n
def excess (n : ℕ) (p a : ℝ) := max (shift n p a) 0
def peak (n : ℕ) (p a : ℝ) := (n : ℝ) * (excess n p a + center (shift n p a))
def ratio (p : ℝ) := A p 2 / A p 1
def extra (n : ℕ) (p : ℝ) := exp (1 + ratio p * log n) * (1 + log n)
def loss (n : ℕ) (p a : ℝ) := 2 * (1 + |shift n p a|) + 1 + 2 * log n

variable {p a : ℝ} {n : ℕ} {s : Shape}

theorem A_pos (hp : 0 < p) (j : ℕ) : 0 < A p j :=
  log_pos (lt_add_of_pos_right _ (pow_pos hp j))

theorem ratio_lt (hp : 0 < p) (hp' : p < 1) : ratio p < 1 := by
  apply (div_lt_one (A_pos hp 1)).mpr
  apply log_lt_log (by positivity)
  rw [pow_one]
  nlinarith

private theorem slope_le (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (n : ℕ)
    {j : ℕ} (hj : 2 ≤ j) :
    a * A p j ≤ ratio p * log n + j * excess n p a := by
  have h : A p j ≤ A p 2 := log_le_log (by positivity)
    (add_le_add_right (pow_le_pow_of_le_one hp.le hp'.le hj) _)
  have he : ratio p * (a * A p 1) = a * A p 2 := by
    unfold ratio
    field_simp [(A_pos hp 1).ne']
  have hb : a * A p 1 ≤ log n + excess n p a := by
    unfold excess shift
    linarith [le_max_left (a * A p 1 - log n) 0]
  have hr : 0 < ratio p := div_pos (A_pos hp 2) (A_pos hp 1)
  have hj' : ratio p ≤ j := (ratio_lt hp hp').le.trans (by exact_mod_cast (show 1 ≤ j by omega))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hr.le
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hj' (le_max_right _ _)) _

private theorem rest_le (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hs : s ∈ types n) :
    (∑ j ∈ s.toFinset, term (a * A p j - log j) (s.count j)) + s.card ≤
      remainder (1 + ratio p * log n) s + (s.sum : ℝ) * excess n p a := by
  rw [← sum_counts, Nat.cast_sum, ← sum_lengths, sum_mul, remainder, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  unfold term
  linarith [mul_le_mul_of_nonneg_left (slope_le hp hp' ha n (length_bounds hs hj).1)
    (Nat.cast_nonneg (α := ℝ) (s.count j))]

private theorem fixed_term (hn : 0 < n) (k : ℕ) (y : ℝ) :
    term y k = (n : ℝ) * profile (y - log n) (k / (n : ℝ)) - factError k := by
  by_cases hk : k = 0
  · subst k; simp [term, profile, factError]
  unfold term profile factError
  rw [log_div (by positivity) (by positivity)]
  field_simp
  ring

private theorem peak_eq (n : ℕ) (p a : ℝ) :
    peak n p a = (n : ℝ) * profile (shift n p a) (center (shift n p a)) := by
  unfold peak excess profile center
  rcases le_total 0 (shift n p a) with h|h
  · rw [max_eq_left h, min_eq_left (one_le_exp h), log_one]; ring
  · rw [max_eq_right h, min_eq_right (exp_le_one_iff.mpr h), log_exp]; ring

def penalty (n : ℕ) (p a : ℝ) (s : Shape) :=
  (n : ℝ) * ((fixed n s / (n : ℝ) - center (shift n p a))^2 / 2) + s.card

theorem score_le (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hn : 0 < n)
    (hs : s ∈ types n) :
    score n p a s + penalty n p a s ≤ peak n p a + remainder (1 + ratio p * log n) s := by
  let k := fixed n s
  let t := shift n p a
  let u := min t 0
  let x := (k : ℝ) / n
  have hx : x ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n)).mpr
    (by exact_mod_cast (show k ≤ n from Nat.sub_le _ _))
  have hc : center u = center t := by
    unfold center u
    rcases le_total t 0 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h, exp_zero, min_self, min_eq_left (one_le_exp h)]
  have he : profile u (center u) = center t := by
    have h : center u = exp u := min_eq_right (exp_le_one_iff.mpr (min_le_right _ _))
    rw [← hc, h, profile, log_exp]
    ring
  have gap := profile_gap u x (by unfold x; positivity) hx
  rw [he, hc] at gap
  have hv : (n : ℝ) * profile t x = n * profile u x + k * excess n p a := by
    have hb : t = u + excess n p a := by
      unfold u t excess
      rw [min_add_max, add_zero]
    have hk : (n : ℝ) * x = k := mul_div_cancel₀ _ (by positivity)
    rw [show profile t x = profile u x + x * excess n p a by
      unfold profile; rw [hb]; ring, mul_add, ← mul_assoc, hk]
  have hr := rest_le hp hp' ha hs
  rw [score, fixed_term hn, penalty, peak]
  change (n:ℝ) * profile t x - factError k + _ + (n * ((x - center t)^2 / 2) + _) ≤
      n * (excess n p a + center t) + _
  have hk : (k:ℝ) + s.sum = n := size_eq hs
  linarith only [hr, hv, (factError_bounds k).1, mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg n),
    congrArg (fun z => z * excess n p a) hk]

private theorem one_ring (hp : 0 < p) (ha : 0 ≤ a) (hn : 2 ≤ n) {k : ℕ}
    (hk : k ∈ counts n) :
    ∃ s ∈ types n, term (a * A p 1) k - log n ≤ score n p a s := by
  obtain ⟨hk,hmiss⟩ := mem_counts.mp hk
  have hl : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  by_cases he : k = n
  · subst k
    refine ⟨0, mem_types.mpr (by simp), ?_⟩
    simpa [score, fixed] using sub_le_self (term (a * A p 1) n) hl
  let j := n - k
  have hj : 2 ≤ j := by unfold j; omega
  have hs : fixed n {j} = k := by simp [fixed, j, Nat.sub_sub_self hk]
  refine ⟨{j}, mem_types.mpr (by simp [j] at *; omega), ?_⟩
  have hlog : log (j : ℝ) ≤ log (n : ℝ) :=
    log_le_log (by have : 0 < j := by omega
                   positivity) (by exact_mod_cast (show j ≤ n from Nat.sub_le _ _))
  rw [score, hs]
  simp only [Multiset.toFinset_singleton, sum_singleton, Multiset.count_singleton_self,
    term, Nat.factorial_one, Nat.cast_one, log_one, one_mul]
  linarith [mul_nonneg ha (A_pos hp j).le]

theorem Z_lower (hp : 0 < p) (ha : 0 ≤ a) (hn : 2 ≤ n) :
    exp (peak n p a - loss n p a) ≤ Z n p a := by
  obtain ⟨k,hk,hk'⟩ := round_profile hn (shift n p a)
  obtain ⟨s,hs,h⟩ := one_ring hp ha hn hk
  have hlog : log (k : ℝ) ≤ log (n : ℝ) := by
    by_cases hz : k = 0
    · simpa [hz] using log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
    exact log_le_log (by positivity) (by exact_mod_cast (mem_counts.mp hk).1)
  have hn' : 0 < n := by omega
  rw [fixed_term hn'] at h
  refine le_trans (exp_le_exp.mpr ?_) (single_le_sum (f := fun t => exp (score n p a t))
    (fun t _ => (exp_pos _).le) hs)
  rw [peak_eq, loss]
  unfold shift at *
  linarith only [h, hk', hlog, (factError_bounds k).2]

theorem Z_upper_event (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hn : 0 < n)
    (S : Finset Shape) (hS : S ⊆ types n) (c : ℝ) (hc : ∀ s ∈ S, c ≤ penalty n p a s) :
    ∑ s ∈ S, exp (score n p a s) ≤ exp (peak n p a - c + extra n p) := by
  let B := 1 + ratio p * log n
  rw [exp_add]
  refine le_trans (b := exp (peak n p a - c) * ∑ s ∈ S, exp (remainder B s)) ?_ ?_
  · rw [mul_sum]
    apply sum_le_sum
    intro s hs
    rw [← exp_add]
    exact exp_le_exp.mpr (by unfold B; linarith [score_le hp hp' ha hn (hS hs), hc s hs])
  · exact mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => (exp_pos _).le)).trans
        (remainder_bound n B)) (exp_pos _).le

theorem log_Z_bounds (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hn : 2 ≤ n) :
    peak n p a - loss n p a ≤ log (Z n p a) ∧
    log (Z n p a) ≤ peak n p a + extra n p := by
  have hl := Z_lower hp ha hn
  have hz := (exp_pos _).trans_le hl
  refine ⟨(le_log_iff_exp_le hz).mpr hl, (log_le_iff_le_exp hz).mpr ?_⟩
  simpa only [sub_zero, Z] using Z_upper_event hp hp' ha (show 0 < n by omega) (types n)
    (Subset.refl _) 0 (fun _ _ => by unfold penalty; positivity)

/-- Either the fixed-point fraction or the density of nontrivial cycles deviates. -/
def bad (n : ℕ) (p a ε : ℝ) := (types n).filter fun s =>
  ε ≤ |fixed n s / (n : ℝ) - center (shift n p a)| ∨ ε * n ≤ s.card

theorem tail_bound (hp : 0 < p) (hp' : p < 1) (ha : 0 ≤ a) (hn : 2 ≤ n)
    {ε : ℝ} (he : 0 < ε) :
    (∑ s ∈ bad n p a ε, exp (score n p a s)) / Z n p a ≤
      exp (extra n p + loss n p a - min (ε^2/2) ε * n) := by
  let c := min (ε^2/2) ε
  have hl := Z_lower hp ha hn
  rw [div_le_iff₀ ((exp_pos _).trans_le hl)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos _).le)
  rw [← exp_add, show extra n p + loss n p a - c * n + (peak n p a - loss n p a) =
    peak n p a - c * n + extra n p by ring]
  refine Z_upper_event hp hp' ha (by omega) _ (filter_subset _ _) _ ?_
  intro s hs
  unfold penalty
  rcases (mem_filter.mp hs).2 with h | h
  · have hsq := pow_le_pow_left₀ he.le h 2
    rw [sq_abs] at hsq
    rw [mul_comm c]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (by linarith)) (by positivity))
      (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h)

end IsingGraphCovers.PaperVII.Cycles
