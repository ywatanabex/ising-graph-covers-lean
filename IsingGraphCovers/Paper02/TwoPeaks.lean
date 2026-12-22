module
public import IsingGraphCovers.Paper01.WindowLaw
public import IsingGraphCovers.Paper01.Rate

/-! Part II, §2.2. The pressure window from the unnormalised variational formula.
The parts of the argument counting particular families of covers are separate. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {q₀ : ℕ → ℝ} {p a : ℝ} {S : ℝ → ℝ}

/-- The additive constant C includes the log cardinality, the reference
pressure multiplied by M q₀ and any extra centring. The same C works for all tests. -/
def Formula (B : ∀ n, Ensemble (n+1) (X n)) (q₀ : ℕ → ℝ) (p a : ℝ) (S : ℝ → ℝ) : Prop :=
  ∃ C : ℕ → ℝ, ∀ f : ℝ → ℝ, Continuous f → ∃ y ∈ Icc (0:ℝ) 1,
    (∀ x ∈ Icc (0:ℝ) 1, S x + f (p+a*x) ≤ S y + f (p+a*y)) ∧
    Tendsto (fun n => (log (∑ i, (B n).weight (q₀ n) i *
      exp (size n * f ((B n).pressure i))) - C n) / size n) atTop (𝓝 (S y + f (p+a*y)))

def BoundedPressure (B : ∀ n, Ensemble (n+1) (X n)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n i, |(B n).pressure i| ≤ C

def laplaceAverage (B : ∀ n, Ensemble (n+1) (X n)) (q : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ i, (B n).prob (q n) i * exp (size n * f ((B n).pressure i))

theorem laplaceAverage_pos (B : ∀ n, Ensemble (n+1) (X n)) (q : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    0 < laplaceAverage B q f n :=
  Finset.sum_pos (fun _ _ => mul_pos ((B n).prob_pos ..) (exp_pos _)) Finset.univ_nonempty

omit [∀ n, Nonempty (X n)] in
private theorem ratio_laplace (n : ℕ) (v : ℝ) (f : ℝ → ℝ) :
    laplaceAverage B (fun n => q₀ n + v) f n =
      (∑ i, (B n).weight (q₀ n) i *
        exp (size n * (v * (B n).pressure i + f ((B n).pressure i)))) /
      (B n).total (q₀ n + v) := by
  unfold laplaceAverage prob
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [div_mul_eq_mul_div, weight, weight, (B n).logZ_eq i, ← exp_add, ← exp_add]
  unfold size
  ring_nf

namespace Formula
variable {v L : ℝ}

theorem shifted (H : Formula B q₀ p a S) (f : ℝ → ℝ) (hf : Continuous f)
    (hmax : ∀ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) ≤ L)
    (hget : ∃ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) = L) :
    ∃ y ∈ Icc (0:ℝ) 1,
      (∀ x ∈ Icc (0:ℝ) 1, S x + v*(p+a*x) + f (p+a*x) ≤ S y + v*(p+a*y) + f (p+a*y)) ∧
      Tendsto (fun n => log (laplaceAverage B (fun n => q₀ n + v) f n) / size n) atTop
        (𝓝 (S y + v*(p+a*y) + f (p+a*y) - L)) := by
  obtain ⟨C,hC⟩ := H
  obtain ⟨x,hx,hg⟩ := hget
  obtain ⟨z,hz,hm,h0⟩ := hC (fun u => v*u) (by fun_prop)
  have hL := le_antisymm (hmax z hz) (hg ▸ hm x hx : L ≤ S z + v * (p+a*z))
  rw [hL] at h0
  obtain ⟨y,hy,hy',h1⟩ := hC (fun u => v*u + f u) (by fun_prop)
  refine ⟨y,hy,fun t ht => by simpa [add_assoc] using hy' t ht, ?_⟩
  rw [add_assoc (S y)]
  apply (h1.sub h0).congr'
  filter_upwards with n
  have denom : (∑ i, (B n).weight (q₀ n) i * exp (size n * (v*(B n).pressure i))) =
      (B n).total (q₀ n + v) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [weight, weight, (B n).logZ_eq i, ← exp_add]
    unfold size
    ring_nf
  rw [denom, ← sub_div, sub_sub_sub_cancel_right, ratio_laplace, log_div]
  · exact (Finset.sum_pos (fun _ _ => mul_pos (exp_pos _) (exp_pos _)) Finset.univ_nonempty).ne'
  · exact ((B n).total_pos _).ne'

/-- For a closed set missing all maximisers, bound its mass using a
nonpositive continuous function which vanishes on that set. -/
theorem exclude (H : Formula B q₀ p a S)
    (hmax : ∀ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) ≤ L)
    (hget : ∃ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) = L)
    {K : Set ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (hn : ∀ u, f u ≤ 0) (hz : ∀ u ∈ K, f u = 0)
    (ht : ∀ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) = L → f (p+a*x) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q₀ n + v) ((B n).region K) ≤ exp (size n * (-δ)) := by
  obtain ⟨y,hy,_,h⟩ := H.shifted f hf hmax hget
  have neg : S y + v*(p+a*y) + f (p+a*y) - L < 0 := by
    rcases (hmax y hy).lt_or_eq with hlt|he
    · linarith [hn (p+a*y)]
    · linarith [ht y hy he]
  obtain ⟨d,hd,hd'⟩ := exists_between neg
  refine ⟨-d,neg_pos.mpr hd',?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hd)] with n h'
  have ub := (div_lt_iff₀ (size_pos n)).mp h'
  rw [neg_neg, mul_comm]
  apply le_trans _ ((log_le_iff_le_exp (laplaceAverage_pos B _ f n)).mp ub.le)
  unfold eventMass laplaceAverage
  calc
    _ = ∑ i ∈ (B n).region K, (B n).prob (q₀ n + v) i *
        exp (size n * f ((B n).pressure i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hz _ ((B n).mem_region.mp hi)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg ((B n).prob_pos ..).le (exp_pos _).le)

/-- A fixed neighbourhood of every maximiser has subexponential mass.
The continuous test is zero at the peak and at most -ε outside. -/
theorem near (H : Formula B q₀ p a S)
    (hmax : ∀ x ∈ Icc (0:ℝ) 1, S x + v * (p+a*x) ≤ L)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : S x + v * (p+a*x) = L)
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n in atTop, exp (size n * (-ε)) ≤
      (B n).eventMass (q₀ n + v) ((B n).region {u | |u-(p+a*x)| < d}) := by
  let f : ℝ → ℝ := fun u => -(ε * |u-(p+a*x)| / d)
  have hn (u : ℝ) : f u ≤ 0 := neg_nonpos.mpr (by positivity)
  obtain ⟨y,hy,hm,h⟩ := H.shifted f (by unfold f; fun_prop) hmax ⟨x,hx,he⟩
  have lb : - (ε/2) < S y + v*(p+a*y) + f (p+a*y) - L := by
    have hh := hm x hx
    rw [he, show f (p+a*x) = 0 by simp [f]] at hh
    linarith
  filter_upwards [h.eventually (lt_mem_nhds lb),
    (exp_decay (half_pos hε)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn' hsmall
  classical
  let A := B n
  let q := q₀ n + v
  let T := A.region {u | |u-(p+a*x)| < d}
  have ub : laplaceAverage B (fun n => q₀ n + v) f n ≤ A.eventMass q T + exp (size n * (-ε)) := by
    calc
      _ ≤ ∑ i, ((if i ∈ T then A.prob q i else 0) + A.prob q i * exp (size n * (-ε))) := by
        apply Finset.sum_le_sum
        intro i _
        change A.prob q i * exp (size n * f (A.pressure i)) ≤ _
        split_ifs with hi
        · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (A.prob_pos ..).le (exp_pos _).le)
          exact mul_le_of_le_one_right (A.prob_pos ..).le (exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (size_pos n).le (hn _)))
        · rw [zero_add]
          apply mul_le_mul_of_nonneg_left _ (A.prob_pos ..).le
          apply exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ (size_pos n).le
          have hh : d ≤ |A.pressure i - (p+a*x)| :=
            le_of_not_gt fun hi' => hi (A.mem_region.mpr hi')
          exact neg_le_neg ((le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hh hε.le))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, A.sum_prob, one_mul,
          ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
  have low := (lt_div_iff₀ (size_pos n)).mp hn'
  rw [mul_comm] at low
  have lower := (lt_log_iff_exp_lt (laplaceAverage_pos B _ f n)).mp low
  have small : 2 * exp (size n * (-ε)) < exp (size n * (-(ε/2))) := by
    rw [show size n * (-ε) = size n * (-(ε/2)) + size n * (-(ε/2)) by ring,
      exp_add, ← mul_assoc]
    exact mul_lt_of_lt_one_left (exp_pos _) (by linarith)
  change exp (size n * (-ε)) ≤ A.eventMass q T
  linarith

/-- The exponential bound at one offset controls all sequences within o(1). -/
theorem move_bound (hb : BoundedPressure B) {K : Set ℝ} {q c : ℕ → ℝ}
    (hq : Tendsto (fun n => q n - c n) atTop (𝓝 0))
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (c n) ((B n).region K) ≤ exp (size n * (-δ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q n) ((B n).region K) ≤ exp (size n * (-δ)) := by
  obtain ⟨C,_,hu⟩ := hb
  obtain ⟨δ,hδ,out⟩ := h
  refine ⟨δ/2,half_pos hδ,?_⟩
  have close := (hq.abs.mul_const (2*C)).eventually
    (gt_mem_nhds (show |(0:ℝ)| * (2*C) < δ/2 by simpa using half_pos hδ))
  filter_upwards [out,close] with n hn hw
  have one : exp (size n * 0) ≤ (B n).eventMass (c n) Finset.univ := by simp [mass_univ]
  refine (B n).upper_exp hn one (D := δ/2) ?_ (by linarith)
  intro i _ j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (show |(B n).pressure i| + |(B n).pressure j| ≤ 2*C by linarith [hu n i,hu n j]))
      (abs_nonneg _)).trans hw.le

theorem single (H : Formula B q₀ p a S) (hb : BoundedPressure B)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ∀ y ∈ Icc (0:ℝ) 1, y ≠ x → S y + v*a*y < S x + v*a*x)
    {q : ℕ → ℝ} (hq : Tendsto (fun n => q n - (q₀ n + v)) atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q n) ((B n).region {u | d ≤ |u-(p+a*x)|}) ≤
        exp (size n * (-δ)) := by
  apply move_bound hb hq
  refine H.exclude (L := S x + v*(p+a*x)) ?_ ⟨x,hx,rfl⟩
    (fun u => min 0 (|u-(p+a*x)| - d)) (by fun_prop)
    (fun _ => min_le_left ..) (fun _ hu => min_eq_left (sub_nonneg.mpr hu)) ?_
  · intro y hy
    by_cases hxy : y = x
    · rw [hxy]
    · linarith [hs y hy hxy]
  · intro y hy he
    have : y = x := by by_contra h; linarith [hs y hy h]
    subst y
    exact lt_of_le_of_lt (min_le_right ..) (by simpa using hd)

theorem peaks (H : Formula B q₀ p a S) (hb : BoundedPressure B)
    (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (hs : ∀ y ∈ Icc (0:ℝ) 1, S y + v*a*y ≤ S 1 + v*a*1 ∧
      (S y + v*a*y = S 1 + v*a*1 ↔ y = x ∨ y = 1)) :
    Peaks B (fun n => q₀ n + v) (p+a*x) (p+a) := by
  have hu : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hl : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.le⟩
  have ub (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      S y + v*(p+a*y) ≤ S 1 + v*(p+a*1) := by linarith [(hs y hy).1]
  refine ⟨by nlinarith [hx.2],hb,?_,?_⟩
  · rintro u (rfl|rfl) d hd ε he
    · exact H.near ub hl (by linarith [(hs x hl).2.mpr (.inl rfl)]) hd he
    · simpa only [mul_one] using H.near ub hu rfl hd he
  · intro d hd
    refine H.exclude ub ⟨1,hu,rfl⟩
      (fun u => min 0 (min |u-(p+a*x)| |u-(p+a)| - d))
      (by fun_prop) (fun _ => min_le_left ..)
      (fun _ h => min_eq_left (sub_nonneg.mpr (le_min h.1 h.2))) ?_
    intro y hy he
    apply lt_of_le_of_lt (min_le_right ..)
    apply sub_neg.mpr
    rcases (hs y hy).2.mp (by linarith) with h|h
    · exact lt_of_le_of_lt (min_le_left ..) (by simpa [h] using hd)
    · exact lt_of_le_of_lt (min_le_right ..) (by simpa [h] using hd)

end Formula
end IsingGraphCovers.Ensemble
