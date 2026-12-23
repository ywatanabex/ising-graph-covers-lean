module

public import IsingGraphCovers.Paper05.Prism
public import IsingGraphCovers.Paper05.Rounding
public import IsingGraphCovers.Paper05.Window

/-! Example 6.9. Rounding on the actual 36 IDs; both orientations inherit
one count. The integer allocation need not have the symmetry of the input. -/
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace IsingGraphCovers.PaperV.Switch.Prism

def label : Edge ≃ Edge36 := Fintype.equivFinOfCardEq counts.2.1
def row (d : Dart) : Fin 5 ≃ ↥(incoming d) :=
  (Fintype.equivFinOfCardEq (by simp [five_incoming] : Fintype.card ↥(incoming d) = 5)).symm
def pred (d : Dart) (k : Fin 5) := (row d k).val
def id36 (d : Dart) := label (edge d)
def share (z : ℝ) (e : Edge36) := proportion z (label.symm e)

theorem share_spec {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (∀ e, 0 ≤ share z e) ∧ ∑ e, share z e = 1 := by
  exact ⟨fun _ => ((simplex hz).1 _).le, (label.symm.sum_comp (proportion z)).trans (simplex hz).2⟩

theorem integer_allocation (r : ℕ) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    ∃ b : Edge36 → ℕ, ∑ e, b e = r ∧ ∀ e, |(b e : ℝ) - r * share z e| < 1 :=
  round_proportions r (share_spec hz).1 (share_spec hz).2

private theorem rows (d : Dart) (g : Dart → ℝ) :
    ∑ k, g (pred d k) = ∑ e ∈ incoming d, g e := by
  rw [← Finset.sum_attach (incoming d) g]
  exact (row d).sum_comp (fun e => g e.val)

theorem pair {N r : ℕ} {z t ν : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hs : 4*(r:ℝ)/(3*N) ∈ Set.Ioo (0:ℝ) (1/4)) (ht : 0 < t)
    (hp : 0 < 1-4*A (4*r/(3*(N:ℝ))) z*t) (he : P (4*r/(3*(N:ℝ))) z (5*t) = 0)
    {b : Edge36 → ℕ} (hb : ∑ e, b e = r) (herr : ∀ e, |(b e : ℝ) - r * share z e| < 1)
    (hν : PositiveRoot pred id36 (fun e => switchWeight N (b e)) ν) :
    RoundedPair pred id36 N r t ν⁻¹ := by
  obtain ⟨y,hy,hy'⟩ := prism_vector hz hs ht hp he
  refine ⟨fun e => r * share z e,b,t⁻¹,ν,fun _ =>
    mul_nonneg (Nat.cast_nonneg _) ((share_spec hz).1 _),?_,hb,herr,?_,hν,by simp,rfl⟩
  · rw [← mul_sum,(share_spec hz).2,mul_one]
  · refine ⟨y,hy,fun d => ?_⟩
    rw [hy' d, inv_mul_cancel_left₀ ht.ne', ← rows]
    simp [switchWeight,share,id36]

/-- The fixed allocation, with arbitrary total-preserving rounding of
error < 1 per edge. Only the integer Perron equation is input. -/
theorem fixed_window {r : ℕ → ℕ} {b : ℕ → Edge36 → ℕ} {ν : ℕ → ℝ}
    (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0))
    (hr' : ∀ᶠ n in atTop, 0 < r n)
    (hi : ∀ᶠ n in atTop, ∑ e, b n e = r n ∧
      (∀ e, |(b n e : ℝ) - r n * share fixed e| < 1) ∧
      PositiveRoot pred id36 (fun e => switchWeight n (b n e)) (ν n)) :
    Tendsto (fun n : ℕ => Real.sqrt n * ((ν n)⁻¹ - (1+4*r n/(3*(n:ℝ)))/5)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (r n:ℝ) / (n:ℝ)^(5/6:ℝ)) atTop (𝓝 0) := by
  let s (n : ℕ) := 4*r n/(3*(n:ℝ))
  have hs : Tendsto s atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := hr.const_mul (4/3:ℝ)
      rw [mul_zero] at h
      exact h.congr fun n => by unfold s; ring
    · filter_upwards [hr',eventually_gt_atTop 0] with n hn hn'
      change 0 < 4*(r n:ℝ)/(3*n)
      positivity
  obtain ⟨t,ht,he⟩ := fixed_branch
  have hpair : ∀ᶠ n in atTop, RoundedPair pred id36 n (r n) (t (s n)) (ν n)⁻¹ := by
    filter_upwards [hi,hs.eventually he,hs.eventually self_mem_nhdsWithin,
      (tendsto_nhdsWithin_iff.mp hs).1.eventually_lt_const (by norm_num : (0:ℝ)<1/4)]
      with n h hn hp hlt
    exact pair fixed_spec.1 ⟨hp,hlt⟩ hn.2.1 hn.2.2 hn.1 h.1 h.2.1 h.2.2
  exact five_sixths (N := fun n : ℕ => (n:ℝ)) (r := fun n => (r n:ℝ))
    ((eventually_gt_atTop 0).mono fun _ h => Nat.cast_pos.mpr h)
    (hr'.mono fun _ h => Nat.cast_pos.mpr h) hr (ht.comp hs)
    ((hs.eventually he).mono fun _ h => h.1) (rounding_negligible hr hpair)

/-- Exact tuning before rounding and an explicit bound afterwards. No
continuity of the choice of allocation, or symmetry after rounding, is used. -/
theorem tuned_window {r : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 0))
    (hr' : ∀ᶠ n in atTop, 0 < r n) :
    ∀ᶠ n : ℕ in atTop, ∃ z ∈ Set.Ioo (0:ℝ) 1, ∃ b : Edge36 → ℕ,
      (∑ e, b e = r n) ∧ (∀ e, |(b e:ℝ) - r n * share z e| < 1) ∧
      ∀ ν : ℝ, PositiveRoot pred id36 (fun e => switchWeight n (b e)) ν →
        |ν⁻¹ - (1+4*r n/(3*(n:ℝ)))/5| ≤ 96 / (n:ℝ) := by
  let s (n : ℕ) := 4*r n/(3*(n:ℝ))
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := hr.const_mul (4/3:ℝ)
    rw [mul_zero] at h
    exact h.congr fun n => by unfold s; ring
  filter_upwards [hs.eventually tuned,hr',eventually_gt_atTop 0,
    hr.eventually_lt_const (by norm_num : (0:ℝ)<1/96),
    hs.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with n h hrn hn hsmall hs'
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨b,hb,he⟩ := integer_allocation (r n) hz
  refine ⟨z,hz,b,hb,he,fun ν hν => ?_⟩
  have hp : 0 < s n := by unfold s; positivity
  have h₁ : 0 < 1-4*A (s n) z*((1+s n)/5) := by
    have hA : A (s n) z ≤ 1 := by unfold A; nlinarith [hz.1]
    nlinarith
  have h₂ : P (s n) z (5*((1+s n)/5)) = 0 := by
    rw [mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
    exact hz'
  have h₃ : 96 * r n ≤ n := by
    have hlt := (div_lt_iff₀ (Nat.cast_pos.mpr hn : 0 < (n:ℝ))).mp hsmall
    exact_mod_cast (show 96 * (r n:ℝ) ≤ n by linarith)
  exact (pair hz ⟨hp,hs'⟩ (by positivity : 0 < (1+s n)/5) h₁ h₂ hb he hν).bound hn h₃

end IsingGraphCovers.PaperV.Switch.Prism
