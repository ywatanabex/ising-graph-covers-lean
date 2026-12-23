module
public import IsingGraphCovers.Paper07.PhaseCost
public import Mathlib.Topology.Semicontinuity.Basic

/-! Theorem A, concentration at the speed M log M. The compact local-law
model, closed-set upper estimate and finite-type lower estimate are inputs.
The tilts below act on the finite set of labelled wirings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII.Principle

open Real Filter Topology Finset
open scoped Classical

variable {X I E : Type} [Fintype E] [DecidableEq E]
  (P : Principle X I) (L : ∀ n, Wiring E n → X)

def speed (n : ℕ) := (n : ℝ) * log n

theorem speed_pos {n : ℕ} (hn : 2 ≤ n) : 0 < speed n := by
  have h : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  exact mul_pos (by linarith) (log_pos h)

/-- The tilt coordinate u is q / log n. -/
def mass (n : ℕ) (u : ℝ) (F : Set (Wiring E n)) :=
  (∑ w : Wiring E n with w ∈ F, exp (speed n * u * P.pressure (L n w))) /
    (Fintype.card (Wiring E n) : ℝ)

/-- With the per-sheet pressure input, the exponential tilt used here is
exactly the original partition function raised to q, even for real q. -/
theorem mass_eq_power {n : ℕ} (hn : 2 ≤ n) (q : ℝ) (F : Set (Wiring E n))
    (Z : Wiring E n → ℝ) (hz : ∀ w, 0 < Z w)
    (hp : ∀ w, P.pressure (L n w) = log (Z w) / n) :
    P.mass L n (q / log n) F = (∑ w : Wiring E n with w ∈ F, (Z w) ^ q) /
      (Fintype.card (Wiring E n) : ℝ) := by
  have hlog : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n from hn))
  unfold mass
  congr 1
  apply sum_congr rfl
  intro w _
  rw [hp w, Real.rpow_def_of_pos (hz w), speed]
  congr 1
  field_simp

def free (n : ℕ) (t : ℝ) := log (P.mass L n t Set.univ) / speed n
def prob (n : ℕ) (u : ℝ) (F : Set (Wiring E n)) :=
  P.mass L n u F / P.mass L n u Set.univ

theorem total_pos (n : ℕ) (t : ℝ) : 0 < P.mass L n t Set.univ := by
  simp only [mass, Set.mem_univ, filter_true]
  exact div_pos (sum_pos (fun i _ => exp_pos _) univ_nonempty)
    (Nat.cast_pos.mpr Fintype.card_pos)

private theorem mass_change (n : ℕ) (hn : 2 ≤ n) (t u B ε : ℝ)
    (hp : ∀ x, |P.pressure x| ≤ B) (hu : |u-t| * B ≤ ε) (F : Set (Wiring E n)) :
    P.mass L n u F ≤ exp (speed n * ε) * P.mass L n t F := by
  rw [mass, mass, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  rw [← exp_add]
  apply exp_le_exp.mpr
  have h : (u-t) * P.pressure (L n w) ≤ ε :=
    (le_abs_self _).trans (by rw [abs_mul]; exact
      (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _)).trans hu)
  linarith only [mul_le_mul_of_nonneg_left h (speed_pos hn).le]

variable [TopologicalSpace X]

/-- These are the one-sided estimates at the fixed value t. They do not
require the partition exponent to converge on the full sequence. -/
structure Estimates (t : ℝ) : Prop where
  continuous : Continuous P.pressure
  usc : UpperSemicontinuous P.entropy
  upper : ∀ F : Set X, IsClosed F → ∀ b : ℝ, (∀ x ∈ F, P.value t x < b) →
    ∀ᶠ n in atTop, P.mass L n t (L n ⁻¹' F) ≤ exp (speed n * b)
  lower : ∀ y d, P.pure y d → 0 < d → ∀ b : ℝ, b < P.value t y →
    ∀ᶠ n in atTop, b < P.free L n t

variable {P L} {t v : ℝ} {u : ℕ → ℝ} {N : ℕ → ℕ}

theorem free_tendsto (est : P.Estimates L t) (ht : 0 < t) (hd : HasDerivAt P.U v t)
    (hb : P.baseRate < P.cost t v) :
    Tendsto (fun n => P.free L n t) atTop (𝓝 (P.U t)) := by
  obtain ⟨d,hd',_,⟨y,hy,he⟩,_⟩ := P.common_size ht hd hb
  refine tendsto_order.mpr ⟨fun b h => est.lower y d hy hd' b (by rwa [he]), ?_⟩
  intro b h
  obtain ⟨c,hc,hb'⟩ := exists_between h
  have hu := est.upper Set.univ isClosed_univ c fun x _ => (P.upper _ ht x).trans_lt hc
  filter_upwards [hu, eventually_ge_atTop 2] with n hn hn'
  rw [Set.preimage_univ] at hn
  apply lt_of_le_of_lt _ hb'
  rw [free, div_le_iff₀ (speed_pos hn'), mul_comm c, log_le_iff_le_exp (P.total_pos L n t)]
  exact hn

variable [CompactSpace X]

private theorem gap (est : P.Estimates L t) (ht : 0 < t) {F : Set X} (hc : IsClosed F)
    (hf : ∀ x ∈ F, P.value t x ≠ P.U t) :
    ∃ b, b < P.U t ∧ ∀ x ∈ F, P.value t x < b := by
  by_cases hn : F.Nonempty
  · have hus : UpperSemicontinuous (P.value t) := by
      change UpperSemicontinuous (fun x => t * P.pressure x + P.entropy x + -(P.rank:ℝ))
      exact (((est.continuous.const_mul t).upperSemicontinuous.add est.usc).add
        continuous_const.upperSemicontinuous)
    obtain ⟨x,hx,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hn hc.isCompact
      (hus.upperSemicontinuousOn F)
    have hl : P.value t x < P.U t := lt_of_le_of_ne (P.upper _ ht x) (hf x hx)
    obtain ⟨b,hb,hb'⟩ := exists_between hl
    exact ⟨b,hb',fun y hy => (hm hy).trans_lt hb⟩
  exact ⟨P.U t - 1,by linarith,fun y hy => (hn ⟨y,hy⟩).elim⟩

/-- Exponential concentration on the entire maximizing set, with varying
tilts u and an arbitrary subsequence N attaining the upper exponent. -/
theorem off_maximizers (est : P.Estimates L t) (ht : 0 < t)
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun k => P.free L (N k) t) atTop (𝓝 (P.U t))) {F : Set X}
    (hc : IsClosed F) (hout : ∀ x ∈ F, P.value t x ≠ P.U t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      P.prob L (N k) (u (N k)) (L (N k) ⁻¹' F) ≤ exp (-c * speed (N k)) := by
  obtain ⟨b,hb,hup⟩ := gap est ht hc hout
  let c := (P.U t - b) / 4
  have hcp : 0 < c := by unfold c; linarith
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn est.continuous.continuousOn
  have hbp : ∀ x, |P.pressure x| ≤ B := fun x => by
    simpa only [Real.norm_eq_abs] using hB x (Set.mem_univ _)
  have hs := ((hu.sub_const t).abs.mul_const B)
  rw [sub_self, abs_zero, zero_mul] at hs
  refine ⟨c,hcp,?_⟩
  filter_upwards [hN.eventually (est.upper F hc b hup), hN.eventually
    (hs.eventually_lt_const hcp), hN.eventually (eventually_ge_atTop 2),
    hf.eventually_const_lt (show P.U t - c < P.U t by linarith)] with k hk he hn hl
  let m := N k
  have hsp := speed_pos hn
  have h₁ := P.mass_change L m hn t (u m) B c hbp he.le (L m ⁻¹' F)
  have h₂ := P.mass_change L m hn (u m) t B c hbp
    (by rw [abs_sub_comm]; exact he.le) Set.univ
  have h₃ : exp (speed m * (P.U t - c)) ≤ exp (speed m * c) * P.mass L m (u m) Set.univ := by
    refine le_trans ?_ h₂
    rw [← le_log_iff_exp_le (P.total_pos L m t), mul_comm]
    exact ((lt_div_iff₀ hsp).mp hl).le
  rw [prob, div_le_iff₀ (P.total_pos L _ _)]
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left hk (exp_pos _).le)
  refine h₄.trans ?_
  rw [← exp_add, show speed m * c + speed m * b =
    (-c * speed m - speed m * c) + speed m * (P.U t - c) by unfold c; ring, exp_add]
  refine (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← exp_add, sub_add_cancel]

variable (P L) in
def Concentrates (N : ℕ → ℕ) (u : ℕ → ℝ) (obs : ∀ n, Wiring E n → ℝ) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    P.prob L (N k) (u (N k)) {w | ε ≤ |obs (N k) w - y|} ≤ exp (-c * speed (N k))

theorem transfer (est : P.Estimates L t) (ht : 0 < t)
    (hN : Tendsto N atTop atTop) (hu : Tendsto u atTop (𝓝 t))
    (hf : Tendsto (fun k => P.free L (N k) t) atTop (𝓝 (P.U t)))
    {f : X → ℝ} {y : ℝ} (hc : Continuous f)
    (hm : ∀ x, P.value t x = P.U t → f x = y)
    (obs : ∀ n, Wiring E n → ℝ) (he : ∀ n, 0 < n → ∀ w, obs n w = f (L n w)) :
    P.Concentrates L N u obs y := by
  intro ε hε
  let F := {x | ε ≤ |f x - y|}
  have hclosed : IsClosed F := isClosed_le continuous_const (hc.sub continuous_const).abs
  obtain ⟨c,hc',h⟩ := off_maximizers est ht hN hu hf hclosed (by
    intro x hx hh
    exact hε.not_ge (by simpa only [F, Set.mem_ofPred, hm x hh, sub_self, abs_zero] using hx))
  refine ⟨c,hc',?_⟩
  filter_upwards [h,hN.eventually (eventually_gt_atTop 0)] with k hk hn
  simp_rw [he _ hn]
  exact hk

end IsingGraphCovers.PaperVII.Principle
