module
public import IsingGraphCovers.Paper07.StrongField
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Theorem A, the variational argument. An index of size zero denotes
the infinite-orbit event. Positive sizes label finite connected types. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII

open Filter Topology

/-- Local-law inputs of Appendix A. The split hypothesis concerns a single
event of positive mass. At mass one take the first law to be the original law. -/
structure Principle (X I : Type) where
  rank : ℕ
  pressure : X → ℝ
  entropy : X → ℝ
  U : ℝ → ℝ
  size : I → ℕ
  weight : X → I → ℝ
  pure : X → ℕ → Prop
  nonneg : ∀ x i, 0 ≤ weight x i
  total : ∀ x, HasSum (weight x) 1
  split : ∀ x i, 0 < weight x i → ∃ y z, pure y (size i) ∧ weight x i ≤ 1 ∧
    pressure x = weight x i * pressure y + (1 - weight x i) * pressure z ∧
    entropy x ≤ weight x i * entropy y + (1 - weight x i) * entropy z
  finite : ∀ y d, pure y d → 0 < d → entropy y = 1 - 1 / d
  infinite : ∀ y, pure y 0 → 1 ≤ entropy y
  upper : ∀ t : ℝ, 0 < t → ∀ x, t * pressure x + entropy x - rank ≤ U t
  attained : ∀ t : ℝ, 0 < t → ∃ x, t * pressure x + entropy x - rank = U t

namespace Principle

variable {X I : Type} (P : Principle X I) {t v : ℝ}

def value (t : ℝ) (x : X) := t * P.pressure x + P.entropy x - P.rank
def cost (t v : ℝ) := t * v - P.U t
def baseRate := (P.rank : ℝ) - 1
def density (x : X) := ∑' i, P.weight x i * (1 / (P.size i : ℝ))
def share (f : ℕ → ℝ) (x : X) := ∑' i, P.weight x i * f (P.size i)

theorem slope_eq (ht : 0 < t) (hd : HasDerivAt P.U v t) {x : X}
    (hx : P.value t x = P.U t) : P.pressure x = v := by
  have hm : IsLocalMin (fun s => P.U s - P.value s x) t := by
    filter_upwards [lt_mem_nhds ht] with s hs
    change P.U t - P.value t x ≤ P.U s - P.value s x
    rw [hx, sub_self]
    exact sub_nonneg.mpr (P.upper s hs x)
  have h := hm.hasDerivAt_eq_zero (hd.sub
    ((((hasDerivAt_id' t).mul_const (P.pressure x)).add_const (P.entropy x)).sub_const (P.rank : ℝ)))
  linarith

/-- A positive-mass piece of a maximizing law is itself maximizing. -/
theorem maximizing_piece (ht : 0 < t) {x : X} (hx : P.value t x = P.U t)
    {i : I} (hi : 0 < P.weight x i) :
    ∃ y, P.pure y (P.size i) ∧ P.value t y = P.U t := by
  obtain ⟨y,z,hy,hw,hp,he⟩ := P.split x i hi
  refine ⟨y,hy,le_antisymm (P.upper t ht y) ?_⟩
  have hz : P.value t z ≤ P.U t := P.upper t ht z
  apply le_of_mul_le_mul_left _ hi
  have h := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hw)
  unfold value at *
  linarith only [hx, congrArg (fun a => t * a) hp, he, h]

theorem charged_size (ht : 0 < t) (hd : HasDerivAt P.U v t)
    {x : X} (hx : P.value t x = P.U t) {i : I} (hi : 0 < P.weight x i) :
    (P.size i = 0 ∧ P.cost t v ≤ P.baseRate) ∨
    (0 < P.size i ∧ P.cost t v = P.baseRate + 1 / (P.size i : ℝ)) := by
  obtain ⟨y, hy, h⟩ := P.maximizing_piece ht hx hi
  have he := P.slope_eq ht hd h
  unfold value at h
  rw [he] at h
  unfold cost baseRate
  rcases Nat.eq_zero_or_pos (P.size i) with hz|hp
  · exact Or.inl ⟨hz, by linarith [P.infinite y (hz ▸ hy)]⟩
  · exact Or.inr ⟨hp, by linarith [P.finite y _ hy hp]⟩

theorem share_eq (x : X) (f : ℕ → ℝ) (b : ℝ)
    (h : ∀ i, 0 < P.weight x i → f (P.size i) = b) : P.share f x = b := by
  have he (i) : P.weight x i * f (P.size i) = P.weight x i * b := by
    rcases (P.nonneg x i).eq_or_lt with hz|hp
    · rw [← hz, zero_mul, zero_mul]
    · rw [h i hp]
  unfold share
  simp_rw [he]
  simpa using ((P.total x).mul_right b).tsum_eq

theorem density_eq (ht : 0 < t) (hd : HasDerivAt P.U v t)
    {x : X} (hx : P.value t x = P.U t) :
    P.density x = max (P.cost t v - P.baseRate) 0 := by
  apply P.share_eq x (fun d => 1 / (d : ℝ))
  intro i hi
  rcases P.charged_size ht hd hx hi with ⟨h,h'⟩|⟨h,h'⟩
  · rw [max_eq_right (sub_nonpos.mpr h'), h]; simp
  · rw [h', add_sub_cancel_left, max_eq_left (by positivity)]

theorem rate_eq (ht : 0 < t) (hd : HasDerivAt P.U v t)
    {x : X} (hx : P.value t x = P.U t) :
    P.baseRate + P.density x = max P.baseRate (P.cost t v) := by
  rw [P.density_eq ht hd hx, add_max, add_sub_cancel, add_zero, max_comm]

theorem small_components (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hb : P.cost t v ≤ P.baseRate) {x : X} (hx : P.value t x = P.U t) (K : ℕ) :
    P.share (fun d => if 0 < d ∧ d ≤ K then 1 else 0) x = 0 := by
  apply P.share_eq
  intro i hi
  rcases P.charged_size ht hd hx hi with ⟨h,_⟩|⟨h,h'⟩
  · simp [h]
  · linarith [show 0 < 1 / (P.size i : ℝ) by positivity]

/-- Above the cost threshold the maximizing size is a single positive
integer for every maximizing law. The pure witness also gives the lower bound. -/
theorem common_size (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hb : P.baseRate < P.cost t v) :
    ∃ d : ℕ, 0 < d ∧ 1 / (d : ℝ) = P.cost t v - P.baseRate ∧
      (∃ y, P.pure y d ∧ P.value t y = P.U t) ∧
      ∀ x, P.value t x = P.U t → P.share (fun k => if k = d then 1 else 0) x = 1 := by
  obtain ⟨x,hx⟩ := P.attained t ht
  obtain ⟨i,hi⟩ : ∃ i, 0 < P.weight x i := by
    by_contra! hn
    have hz : P.weight x = fun _ => 0 := funext fun j => le_antisymm (hn j) (P.nonneg x j)
    have hh := (P.total x).tsum_eq
    simp [hz] at hh
  rcases P.charged_size ht hd hx hi with ⟨_,h⟩|⟨hp,he⟩
  · exact (hb.not_ge h).elim
  refine ⟨P.size i,hp, by linarith, P.maximizing_piece ht hx hi, fun y hy => ?_⟩
  apply P.share_eq
  intro j hj
  rcases P.charged_size ht hd hy hj with ⟨_,h⟩|⟨_,hf⟩
  · exact (hb.not_ge h).elim
  have hi' : 1 / (P.size j : ℝ) = 1 / (P.size i : ℝ) := by linarith
  simp only [one_div, inv_inj, Nat.cast_inj] at hi'
  simp [hi']

end Principle
end IsingGraphCovers.PaperVII
