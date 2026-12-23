module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The variational part of Theorem C. The domain consists of approximable
laws. The regular law is an input, as are the orbit splitting inequalities
and uniform bounds on the pressure and entropy. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVIII

/-- The singletons are split off first. A law without singletons then
splits into an infinite-orbit law and a finite remainder of weight v.
The latter's pressure and entropy are represented by p and h. -/
structure Laws (X : Type) where
  pressure : X → ℝ
  entropy : X → ℝ
  defect : X → ℝ
  infinite : X → Prop
  noOne : X → Prop
  regular : X
  trivial : X
  mix : ℝ → X → X
  regular_inf : infinite regular
  inf_noOne : ∀ x, infinite x → noOne x
  regular_entropy : entropy regular = 1
  trivial_entropy : entropy trivial = 0
  defect_pos : ∀ x, infinite x → x ≠ regular → 0 < defect x
  regular_defect : defect regular = 0
  rich : ∃ x, infinite x ∧ 1 < entropy x
  L : ℝ
  C : ℝ
  lower_pos : 0 < L
  entropy_le : ∀ x, infinite x → entropy x ≤ 1 + C * defect x
  pressure_le : ∀ x, infinite x → L * defect x ≤ pressure regular - pressure x
  gap : pressure regular < pressure trivial
  small : C * (pressure trivial - pressure regular) < L
  split_finite : ∀ x, noOne x → ∃ (v : ℝ) (z : X) (p h : ℝ),
    v ∈ Set.Icc (0 : ℝ) 1 ∧ infinite z ∧ (v = 0 → x = z) ∧
    p ≤ pressure regular ∧ h < 1 ∧
    pressure x = v*p + (1-v)*pressure z ∧
    entropy x ≤ v*h + (1-v)*entropy z
  split_one : ∀ x, ∃ (u : ℝ) (b : X), u ∈ Set.Icc (0 : ℝ) 1 ∧ noOne b ∧
    x = mix u b ∧ pressure x = u*pressure trivial + (1-u)*pressure b ∧
    entropy x ≤ (1-u)*entropy b
  mix_zero : ∀ x, mix 0 x = x
  mix_one : ∀ x, mix 1 x = trivial
  mix_pressure : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    pressure (mix u regular) = u*pressure trivial + (1-u)*pressure regular
  mix_lower : ∀ u ∈ Set.Icc (0 : ℝ) 1, 1-u ≤ entropy (mix u regular)

namespace Laws
variable {X : Type} (P : Laws X)

/-- Omit the common additive constant given by the negative cycle rank. -/
def value (l : ℝ) (x : X) := l * P.pressure x + P.entropy x
def connectedMax (l : ℝ) (x : X) :=
  P.infinite x ∧ ∀ y, P.infinite y → P.value l y ≤ P.value l x
def allMax (l : ℝ) (x : X) := ∀ y, P.value l y ≤ P.value l x

def slopes : Set ℝ :=
  {a | ∃ x, P.infinite x ∧ 0 < P.defect x ∧
    a = (P.entropy x - 1) / (P.pressure P.regular - P.pressure x)}
def entry := sSup P.slopes
def exit := 1 / (P.pressure P.trivial - P.pressure P.regular)

theorem pressure_gap {x : X} (hi : P.infinite x) (hd : 0 < P.defect x) :
    0 < P.pressure P.regular - P.pressure x :=
  lt_of_lt_of_le (mul_pos P.lower_pos hd) (P.pressure_le x hi)

theorem positive_slope : ∃ a ∈ P.slopes, 0 < a := by
  obtain ⟨x,hi,hh⟩ := P.rich
  have hd := P.defect_pos x hi (by rintro rfl; rw [P.regular_entropy] at hh; exact lt_irrefl _ hh)
  exact ⟨_, ⟨x,hi,hd,rfl⟩, div_pos (sub_pos.mpr hh) (P.pressure_gap hi hd)⟩

theorem slope_upper : P.C / P.L ∈ upperBounds P.slopes := by
  rintro a ⟨x,hi,hd,rfl⟩
  have hp := P.pressure_gap hi hd
  have hc : 0 ≤ P.C := by
    obtain ⟨z,hz,h⟩ := P.rich
    have d := P.defect_pos z hz (by rintro rfl; rw [P.regular_entropy] at h; exact lt_irrefl _ h)
    exact nonneg_of_mul_nonneg_left (by linarith [P.entropy_le z hz]) d
  apply (div_le_div_iff₀ hp P.lower_pos).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (P.pressure_le x hi) hc,
    mul_le_mul_of_nonneg_right (P.entropy_le x hi) P.lower_pos.le]

theorem thresholds : 0 < P.entry ∧ P.entry < P.exit := by
  obtain ⟨a,ha,pos⟩ := P.positive_slope
  refine ⟨pos.trans_le (le_csSup ⟨_, P.slope_upper⟩ ha),
    lt_of_le_of_lt (csSup_le ⟨a, ha⟩ P.slope_upper) ?_⟩
  exact (div_lt_div_iff₀ P.lower_pos (sub_pos.mpr P.gap)).mpr (by simpa using P.small)

theorem connected_iff (l : ℝ) : P.connectedMax l P.regular ↔ P.entry ≤ l := by
  obtain ⟨a,ha,_⟩ := P.positive_slope
  constructor
  · intro h
    refine csSup_le ⟨a,ha⟩ ?_
    rintro _ ⟨x,hi,hd,rfl⟩
    apply (div_le_iff₀ (P.pressure_gap hi hd)).mpr
    have hv := h.2 x hi
    unfold value at hv
    rw [P.regular_entropy] at hv
    linarith
  · intro h
    refine ⟨P.regular_inf, ?_⟩
    intro x hi
    by_cases he : x = P.regular
    · rw [he]
    have hd := P.defect_pos x hi he
    have hv := (div_le_iff₀ (P.pressure_gap hi hd)).mp
      ((le_csSup ⟨_, P.slope_upper⟩ (show _ ∈ P.slopes from ⟨x,hi,hd,rfl⟩)).trans h)
    unfold value
    rw [P.regular_entropy]
    linarith

theorem connected_strict {l : ℝ} (hl : P.entry < l) {x : X}
    (hi : P.infinite x) (he : x ≠ P.regular) :
    P.value l x < P.value l P.regular := by
  have h := ((P.connected_iff P.entry).mpr le_rfl).2 x hi
  have hp := P.pressure_gap hi (P.defect_pos x hi he)
  unfold value at *
  nlinarith [mul_pos (sub_pos.mpr hl) hp]

theorem connected_unique {l : ℝ} (hl : P.entry < l) (x : X) :
    P.connectedMax l x ↔ x = P.regular := by
  refine ⟨fun h => Classical.byContradiction fun he =>
    (P.connected_strict hl h.1 he).not_ge (h.2 _ P.regular_inf), ?_⟩
  rintro rfl
  exact (P.connected_iff l).mpr hl.le


theorem blend_le {u a b m x : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ≤ u * a + (1 - u) * b) (ha : a ≤ m) (hb : b ≤ m) :
    x ≤ m ∧ (m ≤ x → (u = 0 ∨ m ≤ a) ∧ (u = 1 ∨ m ≤ b)) := by
  have h₁ := mul_nonneg hu.1 (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hb)
  refine ⟨by linarith, fun he => ⟨?_, ?_⟩⟩
  · by_cases h : u = 0
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun h' => by
      linarith [mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h)) (sub_pos.mpr h')])
  · by_cases h : u = 1
    · exact Or.inl h
    exact Or.inr (le_of_not_gt fun h' => by
      linarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne hu.2 h)) (sub_pos.mpr h')])

/-- Finite orbits of size at least two are strictly suboptimal, including
at entry. -/
theorem noOne_bound {l : ℝ} (hl : P.entry ≤ l) {x : X} (hx : P.noOne x) :
    P.value l x ≤ P.value l P.regular ∧
    (P.value l P.regular ≤ P.value l x → P.infinite x) := by
  obtain ⟨v,z,p,h,hv,hi,he,hp,hh,hpx,hhx⟩ := P.split_finite x hx
  have hs : l * p + h < P.value l P.regular := by
    unfold value
    rw [P.regular_entropy]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp
      (P.thresholds.1.le.trans hl)) hh
  have bound : P.value l x ≤ v * (l*p+h) + (1-v) * P.value l z := by
    unfold value
    rw [hpx]
    linarith
  have hblend := blend_le hv bound hs.le (((P.connected_iff l).mpr hl).2 z hi)
  refine ⟨hblend.1, fun hge => ?_⟩
  rwa [he ((hblend.2 hge).1.resolve_right hs.not_ge)]

theorem noOne_unique {l : ℝ} (hl : P.entry < l) {x : X}
    (hx : P.noOne x) (hge : P.value l P.regular ≤ P.value l x) :
    x = P.regular := by
  by_contra he
  exact (P.connected_strict hl ((P.noOne_bound hl.le hx).2 hge) he).not_ge hge

theorem before_exit (l : ℝ) :
    P.value l P.trivial ≤ P.value l P.regular ↔ l ≤ P.exit := by
  unfold value exit
  rw [P.trivial_entropy, P.regular_entropy, le_div_iff₀ (sub_pos.mpr P.gap)]
  constructor <;> intro h <;> linarith

theorem above_exit (l : ℝ) :
    P.value l P.regular ≤ P.value l P.trivial ↔ P.exit ≤ l := by
  unfold value exit
  rw [P.trivial_entropy, P.regular_entropy, div_le_iff₀ (sub_pos.mpr P.gap)]
  constructor <;> intro h <;> linarith

theorem split_bound {l m : ℝ} (hl : P.entry ≤ l)
    (ht : P.value l P.trivial ≤ m) (hr : P.value l P.regular ≤ m) (x : X) :
    P.value l x ≤ m ∧ (m ≤ P.value l x →
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ b, P.noOne b ∧ x = P.mix u b ∧
        (u = 0 ∨ m ≤ P.value l P.trivial) ∧ (u = 1 ∨ m ≤ P.value l b)) := by
  obtain ⟨u,b,hu,hb,he,hp,hh⟩ := P.split_one x
  have hb' : P.value l b ≤ m := (P.noOne_bound hl hb).1.trans hr
  have hx : P.value l x ≤ u * P.value l P.trivial + (1-u) * P.value l b := by
    unfold value
    rw [P.trivial_entropy, hp]
    linarith
  have h := blend_le hu hx ht hb'
  exact ⟨h.1, fun hge => ⟨u,hu,b,hb,he,h.2 hge⟩⟩

theorem all_iff (l : ℝ) :
    P.allMax l P.regular ↔ P.entry ≤ l ∧ l ≤ P.exit := by
  constructor
  · intro h
    exact ⟨(P.connected_iff l).mp ⟨P.regular_inf,fun x _ => h x⟩,
      (P.before_exit l).mp (h _)⟩
  · rintro ⟨hl,hu⟩ x
    exact (P.split_bound hl ((P.before_exit l).mpr hu) le_rfl x).1

theorem interior {l : ℝ} (hl : P.entry < l) (hu : l < P.exit) (x : X) :
    P.allMax l x ↔ x = P.regular := by
  constructor
  · intro h
    obtain ⟨u,_,b,hb,he,h₁,h₂⟩ :=
      (P.split_bound hl.le ((P.before_exit l).mpr hu.le) le_rfl x).2 (h _)
    have hzero := h₁.resolve_right (fun e => hu.not_ge ((P.above_exit l).mp e))
    subst u
    rw [he, P.mix_zero]
    exact P.noOne_unique hl hb (h₂.resolve_left zero_ne_one)
  · rintro rfl
    exact (P.all_iff l).mpr ⟨hl.le, hu.le⟩

theorem crossing (x : X) :
    P.allMax P.exit x ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, x = P.mix u P.regular := by
  have hl := P.thresholds.2
  have ht := (P.before_exit P.exit).mpr le_rfl
  constructor
  · intro h
    obtain ⟨u,hu,b,hb,he,_,h₂⟩ := (P.split_bound hl.le ht le_rfl x).2 (h _)
    refine ⟨u,hu,?_⟩
    rcases h₂ with rfl | hge
    · rw [he, P.mix_one, P.mix_one]
    · rw [he, P.noOne_unique hl hb hge]
  · rintro ⟨u,hu,rfl⟩ y
    refine ((P.all_iff _).mpr ⟨hl.le,le_rfl⟩ y).trans ?_
    have eq := le_antisymm ht ((P.above_exit P.exit).mpr le_rfl)
    unfold value at *
    rw [P.trivial_entropy,P.regular_entropy] at eq
    rw [P.mix_pressure u hu, P.regular_entropy]
    linarith [P.mix_lower u hu, congrArg (fun a : ℝ => u * a) eq]

/-- At the crossing the pressure recovers the unique singleton weight. -/
theorem crossing_weight (x : X) (hx : P.allMax P.exit x) :
    ∃! u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 ∧ x = P.mix u P.regular := by
  obtain ⟨u,hu,hx⟩ := (P.crossing x).mp hx
  refine ⟨u, ⟨hu,hx⟩, ?_⟩
  rintro v ⟨hv,he⟩
  have eq := congrArg P.pressure (he.symm.trans hx)
  rw [P.mix_pressure v hv, P.mix_pressure u hu] at eq
  apply mul_right_cancel₀ (sub_pos.mpr P.gap).ne'
  linarith

theorem after_exit {l : ℝ} (hl : P.exit < l) (x : X) :
    P.allMax l x ↔ x = P.trivial := by
  have hreg : P.value l P.regular < P.value l P.trivial :=
    lt_of_not_ge (fun h => hl.not_ge ((P.before_exit l).mp h))
  have he := P.thresholds.2.trans hl
  constructor
  · intro h
    obtain ⟨u,_,b,hb,hx,_,h₂⟩ := (P.split_bound he.le le_rfl hreg.le x).2 (h _)
    have hk := h₂.resolve_right (fun hge =>
      hreg.not_ge (hge.trans (P.noOne_bound he.le hb).1))
    rw [hx, hk, P.mix_one]
  · rintro rfl y
    exact (P.split_bound he.le le_rfl hreg.le y).1

/-- Theorem C(a,b) for an arbitrary domain satisfying the local-law inputs. -/
theorem theoremC :
    (0 < P.entry ∧ P.entry < P.exit) ∧
    (∀ l, P.connectedMax l P.regular ↔ P.entry ≤ l) ∧
    (∀ l, P.entry < l → ∀ x, P.connectedMax l x ↔ x = P.regular) ∧
    (∀ l, P.allMax l P.regular ↔ P.entry ≤ l ∧ l ≤ P.exit) ∧
    (∀ l, P.entry < l → l < P.exit → ∀ x, P.allMax l x ↔ x = P.regular) ∧
    (∀ x, P.allMax P.exit x ↔ ∃ u ∈ Set.Icc (0 : ℝ) 1, x = P.mix u P.regular) ∧
    (∀ l, P.exit < l → ∀ x, P.allMax l x ↔ x = P.trivial) :=
  ⟨P.thresholds, P.connected_iff, fun _ => P.connected_unique, P.all_iff,
    fun _ => P.interior, P.crossing, fun _ => P.after_exit⟩

end Laws
end IsingGraphCovers.PaperVIII
