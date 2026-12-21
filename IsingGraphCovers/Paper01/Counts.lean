module
public import IsingGraphCovers.Paper01.Peaks
public import IsingGraphCovers.Paper01.Rate

/-! Part I, Theorem A. Transfer the uniform untilted two-term count to
the critical tilt. All bounds are on actual finite event probabilities. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)]

def width (n : ℕ) := (log (size n))⁻¹ ^ 2
def tilt (r a k : ℝ) (n : ℕ) := (r * log (size n) + k) / a
def baseScore (r : ℝ) (n : ℕ) (x : ℝ) := Rate.rate r 0 x - r * log (size n) * x

/-- An elementary binning bound. Representatives are actual points of S.
Thus no regularity of S or modulus of continuity of a score is required. -/
theorem grid_bound {n : ℕ} [Nonempty (X n)] (A : Ensemble (n+1) (X n)) (q : ℝ)
    (u : X n → ℝ) (unit : ∀ i, u i ∈ Icc (0:ℝ) 1) (S : Finset (X n))
    {w : ℝ} (hw : 1 ≤ size n * w) {L : ℝ} (hL : 0 ≤ L)
    (localBd : ∀ i ∈ S,
      A.eventMass q (Finset.univ.filter (fun j => |u j-u i| ≤ w)) ≤ L) :
    A.eventMass q S ≤ (size n + 1) * L := by
  let bin := fun i => ⌊size n * u i⌋₊
  have hn := size_pos n
  have le (i : X n) : (bin i : ℝ) ≤ size n * u i :=
    Nat.floor_le (mul_nonneg hn.le (unit i).1)
  have mem (i : X n) (_ : i ∈ S) : bin i ∈ Finset.range (n+2) := by
    have top := (le i).trans (mul_le_of_le_one_right hn.le (unit i).2)
    unfold size at top
    rw [Finset.mem_range]
    have : bin i ≤ n+1 := by exact_mod_cast top
    omega
  have dist (i j : X n) (he : bin i = bin j) : u i-u j ≤ w := by
    apply le_of_mul_le_mul_left _ hn
    have a : size n * u i < (bin i : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [he] at a
    linarith [le j]
  unfold eventMass
  rw [← Finset.sum_fiberwise_of_maps_to mem]
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+2), L := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases ne : (S.filter (fun i => bin i = k)).Nonempty
      · obtain ⟨i,hi⟩ := ne
        obtain ⟨hi,hik⟩ := Finset.mem_filter.mp hi
        apply le_trans _ (localBd i hi)
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (A.prob_pos ..).le)
        intro j hj
        have he := (Finset.mem_filter.mp hj).2.trans hik.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_le.mpr
          ⟨by linarith [dist i j he.symm],dist j i he⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]
        exact hL
    _ = _ := by simp only [size,Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring

theorem width_vanish : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa [Function.comp_def] using ((tendsto_log_atTop.comp size_atTop).inv_tendsto_atTop.pow 2)

theorem mesh_fits : ∀ᶠ n in atTop, 1 ≤ size n * width n := by
  have small : Tendsto (fun n => log (size n)^2 / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp size_atTop
  filter_upwards [size_atTop.eventually (eventually_gt_atTop 1),
    small.eventually_lt_const one_pos] with n hn he
  have pos := pow_pos (log_pos hn) 2
  rw [width, inv_pow, ← div_eq_mul_inv, le_div_iff₀ pos, one_mul]
  exact ((div_lt_one (size_pos n)).mp he).le

theorem grid_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, size n + 1 ≤ exp (size n * ε) := by
  have small : Tendsto (fun n => log (size n) / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp size_atTop
  have ev := ((size_atTop.inv_tendsto_atTop.const_mul (log 2)).add small).eventually_lt_const (show log 2 * 0 + 0 < ε by simpa using he)
  filter_upwards [size_atTop.eventually (eventually_ge_atTop 1), ev] with n hn hs
  have hp := size_pos n
  apply le_trans (show size n + 1 ≤ 2*size n by linarith)
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) hp.ne', mul_comm (size n)]
  apply (div_le_iff₀ hp).mp
  simpa [div_eq_mul_inv,add_mul] using hs.le

theorem tilt_error (r k : ℝ) :
    Tendsto (fun n => |r*log (size n)+k| * width n) atTop (𝓝 0) := by
  have small := (tendsto_log_atTop.comp size_atTop).inv_tendsto_atTop
  have lim := ((small.const_mul r).add (width_vanish.const_mul k)).abs
  simp only [mul_zero,add_zero,abs_zero] at lim
  apply lim.congr'
  filter_upwards [size_atTop.eventually (eventually_gt_atTop 1)] with n hn
  change |r * (log (size n))⁻¹ + k * width n| = _
  conv_rhs => rhs; rw [← abs_of_nonneg (show 0 ≤ width n from sq_nonneg _)]
  rw [← abs_mul]
  congr 1
  have nz := (log_pos hn).ne'
  unfold width
  field_simp

/-- Theorem A(a), in exponential form. This includes the support bound
and the affine identity p = pB + a X. No assumption at any nonzero tilt. -/
structure Count (B : ∀ n, Ensemble (n+1) (X n)) (r a pB : ℝ)
    (u : ∀ n, X n → ℝ) : Prop where
  ha : 0 < a
  unit : ∀ n i, u n i ∈ Icc (0:ℝ) 1
  pressure : ∀ n i, (B n).pressure i = pB + a * u n i
  localCount : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
    let P := (B n).eventMass 0 (Finset.univ.filter fun i => |u n i-x| ≤ width n)
    exp (size n * (baseScore r n x-ε)) ≤ P ∧ P ≤ exp (size n * (baseScore r n x+ε))


variable [∀ n, Nonempty (X n)] {B : ∀ n, Ensemble (n+1) (X n)}
  {r a pB : ℝ} {u : ∀ n, X n → ℝ}

namespace Count

def band (u : ∀ n, X n → ℝ) (n : ℕ) (x : ℝ) : Finset (X n) :=
  Finset.univ.filter fun i => |u n i - x| ≤ width n

/-- At a critical tilt, compare *any two* windows without needing the
normalizing constant. The logarithmic leading terms cancel exactly. -/
theorem windows (H : Count B r a pB u) (k : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (B n).eventMass (tilt r a k n) (band u n x) ≤
      exp (size n * (Rate.rate r k x - Rate.rate r k y + ε)) *
      (B n).eventMass (tilt r a k n) (band u n y) := by
  have hv : 0 < ε/4 := by positivity
  filter_upwards [H.localCount _ hv, (tilt_error r k).eventually_lt_const hv]
    with n hn small x hx y hy
  let t := r * log (size n) + k
  have cmp (z : ℝ) (i : X n) (hi : i ∈ band u n z) : |t * (u n i - z)| ≤ ε/4 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (abs_nonneg t)).trans small.le
  have main : ∀ i ∈ band u n x, ∀ j ∈ band u n y,
      (tilt r a k n - 0) * ((B n).pressure i - (B n).pressure j) ≤
      t * (x-y) + ε/2 := by
    intro i hi j hj
    rw [sub_zero,H.pressure,H.pressure,add_sub_add_left_eq_sub,← mul_sub,
      ← mul_assoc,tilt,div_mul_cancel₀ _ H.ha.ne']
    change t * _ ≤ _
    linarith [(abs_le.mp (cmp x i hi)).2,(abs_le.mp (cmp y j hj)).1]
  have eq : t * (x-y) + ε/2 + (baseScore r n x + ε/4) - (baseScore r n y - ε/4) =
      Rate.rate r k x - Rate.rate r k y + ε := by unfold t baseScore Rate.rate; ring
  rw [← eq]
  exact (B n).compare_exp (hn x hx).2 (hn y hy).1 main

/-- Upper estimate on any family of events at once. The loss for summing
M+1 bins is absorbed in the arbitrarily small exponential slack. -/
theorem compare_set (H : Count B r a pB u) (k : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ Icc (0:ℝ) 1, ∀ (S : Finset (X n)) (D : ℝ),
      (∀ i ∈ S, Rate.rate r k (u n i) - Rate.rate r k y ≤ D) →
      (B n).eventMass (tilt r a k n) S ≤
        exp (size n * (D+ε)) * (B n).eventMass (tilt r a k n) (band u n y) := by
  filter_upwards [mesh_fits, H.windows k (half_pos he), grid_cost (half_pos he)]
    with n hw hn hc y hy S D hg
  let q := tilt r a k n
  let R := (B n).eventMass q (band u n y)
  have hr : 0 ≤ R := (B n).eventMass_nonneg ..
  refine (grid_bound (B n) q (u n) (H.unit n) S hw
    (L := exp (size n * (D+ε/2)) * R) (by positivity) ?_).trans ?_
  · intro i hi
    apply (hn (u n i) (H.unit n i) y hy).trans
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add (hg i hi) le_rfl) (size_pos n).le)) hr
  · apply (mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos _).le hr)).trans
    rw [← mul_assoc,← exp_add, show size n * (ε/2) + size n * (D+ε/2) =
        size n * (D+ε) by ring]

end Count
end IsingGraphCovers.Ensemble
