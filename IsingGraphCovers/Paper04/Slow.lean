module
public import IsingGraphCovers.Paper04.Barrier
public import IsingGraphCovers.Paper04.Chain

/-! Worst-case total variation via all events, with no reversibility assumption.
The exponential lower bound is expressed for every exponent below the barrier,
and applies also to chains that never mix. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Chain
open Real Finset
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {K : Ω → Ω → ℝ} {μ : Ω → ℝ}

def Mixed (K : Ω → Ω → ℝ) (μ : Ω → ℝ) (k : ℕ) :=
  ∀ z S, |(∑ u ∈ S, μ u) - ∑ u ∈ S, power K k z u| ≤ 1/4

theorem not_mixed (hK : Stochastic K) (nn : ∀ a, 0 ≤ μ a)
    (one : ∑ a, μ a = 1) (hs : Stationary K μ) (S : Finset Ω)
    (hm : 0 < ∑ a ∈ S, μ a) (hh : ∑ a ∈ S, μ a ≤ 1/2)
    {k : ℕ} (h : 4 * (k * flow K μ S) < ∑ a ∈ S, μ a) : ¬ Mixed K μ k := by
  obtain ⟨z,_,hz⟩ := bottleneck hK nn one hs S hm hh k h
  exact fun m => hz.not_ge (le_trans (le_abs_self _) (m z Sᶜ))

theorem flow_le (hK : Stochastic K) (nn : ∀ a, 0 ≤ μ a) {A S : Finset Ω}
    (cross : ∀ a ∈ S, ∀ b ∈ Sᶜ, 0 < K a b → a ∈ A) :
    flow K μ S ≤ ∑ a ∈ A, μ a := by
  unfold flow
  refine le_trans (b := ∑ a ∈ S, if a ∈ A then μ a else 0) (sum_le_sum ?_) ?_
  · intro a ha
    split
    · rw [← mul_sum]
      exact mul_le_of_le_one_right (nn _) ((sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => hK.nonneg a _)).trans_eq (hK.row a))
    next no =>
      apply le_of_eq
      exact sum_eq_zero (fun b hb => by
        rw [le_antisymm (not_lt.mp (fun h => no (cross _ ha _ hb h))) (hK.nonneg a b),mul_zero])
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => nn _)

def above (f : Ω → ℝ) (y : ℝ) := univ.filter fun i => y < f i

theorem cut (hK : Stochastic K) (nn : ∀ a, 0 ≤ μ a) (one : ∑ a, μ a = 1)
    (hs : Stationary K μ) (f : Ω → ℝ) {y r : ℝ} (hr : 0 < r)
    (hi : r ≤ ∑ a ∈ above f y, μ a) (lo : r ≤ ∑ a ∈ (above f y)ᶜ, μ a)
    (A : Finset Ω) (same : ∀ a b, 0 < K a b → a ∉ A → (y < f a ↔ y < f b))
    {k : ℕ} (cost : 4 * (k * ∑ a ∈ A, μ a) < r) :
    ¬ Mixed K μ k := by
  let S := above f y
  have split : ∑ a ∈ S, μ a + ∑ a ∈ Sᶜ, μ a = 1 := (sum_add_sum_compl ..).trans one
  obtain ⟨T,ht,ht',alt⟩ : ∃ T : Finset Ω, r ≤ ∑ a ∈ T, μ a ∧
      ∑ a ∈ T, μ a ≤ 1/2 ∧ (T = S ∨ T = Sᶜ) := by
    rcases le_total (∑ a ∈ S, μ a) (1/2) with h|h
    · exact ⟨S,hi,h,.inl rfl⟩
    exact ⟨Sᶜ,lo,by linarith,.inr rfl⟩
  apply not_mixed hK nn one hs T (hr.trans_le ht) ht'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (flow_le hK nn ?_) (Nat.cast_nonneg k)) (by norm_num))
      (cost.trans_le ht)
  intro a ha b hb h
  by_contra h'
  have eq : a ∈ S ↔ b ∈ S := by simpa [S,above] using same a b h h'
  rcases alt with rfl|rfl <;> simp only [mem_compl,not_not] at ha hb <;> tauto

theorem slow (hK : Stochastic K) (nn : ∀ a, 0 ≤ μ a) (one : ∑ a, μ a = 1)
    (hs : Stationary K μ) (f : Ω → ℝ) {y d r : ℝ} (hr : 0 < r)
    (hi : r ≤ ∑ a ∈ above f y, μ a) (lo : r ≤ ∑ a ∈ (above f y)ᶜ, μ a)
    (step : ∀ a b, 0 < K a b → |f a - f b| ≤ d)
    {k : ℕ} (cost : 4 * (k * ∑ a ∈ univ.filter (fun i => |f i - y| ≤ d), μ a) < r) :
    ¬ Mixed K μ k := by
  refine cut hK nn one hs f hr hi lo _ ?_ cost
  intro a b h hn
  have u := abs_le.mp (step a b h)
  simp only [mem_filter,mem_univ,true_and,not_le,lt_abs] at hn
  rcases hn with hn|hn <;> constructor <;> intro <;> linarith

end IsingGraphCovers.Chain

namespace IsingGraphCovers.Tetrahedron
open Real Finset Filter Ensemble Chain
open scoped Topology Classical

abbrev States (n : ℕ) := Wiring (Fin 6) (n+1)

/-- A common upper bound over tilts also bounds the wiring marginal.
This property is preserved by arbitrary probability mixtures. -/
def Dominated {Ω : Type} [Fintype Ω] (J : ℝ) (n : ℕ) (wire : Ω → States n) (μ : Ω → ℝ) :=
  ∀ S : Finset (States n), ∀ c : ℝ, (∀ q : ℝ, (covers J n).eventMass q S ≤ c) →
    (∑ a ∈ univ.filter (fun a => wire a ∈ S), μ a) ≤ c

theorem tilt_dominated (J : ℝ) (n : ℕ) (q : ℝ) :
    Dominated J n id ((covers J n).prob q) := by
  intro S c h
  simpa [eventMass] using h q

variable {J x y : ℝ} {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (Ω n)]

def LocalMoves (K : ∀ n, Ω n → Ω n → ℝ) (f : ∀ n, Ω n → ℝ) :=
  ∀ d > (0:ℝ), ∀ᶠ n in atTop, ∀ a b, 0 < K n a b → |f n a - f n b| ≤ d

def Both (μ : ∀ n, Ω n → ℝ) (f : ∀ n, Ω n → ℝ) (y : ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    exp (size n * (-ε)) ≤ ∑ i ∈ above (f n) y, μ n i ∧
    exp (size n * (-ε)) ≤ ∑ i ∈ (above (f n) y)ᶜ, μ n i

def Slow (K : ∀ n, Ω n → Ω n → ℝ) (μ : ∀ n, Ω n → ℝ) (D : ℝ) :=
  ∀ b < D, ∀ᶠ n in atTop, ∀ k : ℕ, (k:ℝ) ≤ exp (size n*b) → ¬ Mixed (K n) (μ n) k

theorem Law.slow (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    {K : ∀ n, Ω n → Ω n → ℝ} {μ : ∀ n, Ω n → ℝ} (wire : ∀ n, Ω n → States n)
    (hK : ∀ n, Stochastic (K n)) (nn : ∀ n i, 0 ≤ μ n i) (one : ∀ n, ∑ i, μ n i = 1)
    (stat : ∀ n, Stationary (K n) (μ n)) (dom : ∀ n, Dominated J n (wire n) (μ n))
    (step : LocalMoves K (fun n a => X J n (wire n a)))
    (mass : Both μ (fun n a => X J n (wire n a)) y) :
    Slow K μ (barrier x y) := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨d,hd,h⟩ := H.suppression jump hy hc'
  let ε := (c-b)/2
  have he : 0 < ε := by unfold ε; linarith
  have small := (exp_decay he).eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [h,step d hd,mass ε he,small] with n hu hs hm hl k hk
  apply Chain.slow (hK n) (nn n) (one n) (stat n) _ (exp_pos _) hm.1 hm.2 hs
  have upper := dom n (slab J y d n) _ hu
  simp only [slab,mem_filter,mem_univ,true_and] at upper
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul hk upper (sum_nonneg (fun _ _ => nn _ _)) (exp_pos _).le) (by norm_num)) ?_
  rw [← exp_add,show size n*b+size n*(-c) = size n*(-ε)+size n*(-ε) by unfold ε; ring,
    exp_add,← mul_assoc]
  exact mul_lt_of_lt_one_left (exp_pos _) (by linarith)

end IsingGraphCovers.Tetrahedron
