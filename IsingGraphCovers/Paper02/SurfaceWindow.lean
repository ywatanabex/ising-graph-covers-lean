module
public import IsingGraphCovers.Paper02.TwoPeaks

/-! Part II. The two logarithmic terms select one or two limiting pressures.
The only probabilistic inputs are the variational formula and bounded pressures.
In particular, no convergence of the relative weights of the peaks is assumed. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology

def score (A b α β x : ℝ) :=
  A + b*x - α*(x*log x) + β*((1-x)*log (1-x))

def offset (b α β a x : ℝ) :=
  (α + β - b + α*log x + β*log (1-x))/a

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {q₀ : ℕ → ℝ} {p a A b α β : ℝ}

namespace Formula
/-- The continuous response, including saturation at the endpoint. -/
theorem one_log (H : Formula B q₀ p a (score A b α 0)) (hb : BoundedPressure B)
    (hα : 0 < α) (v : ℝ) {q : ℕ → ℝ}
    (hq : Tendsto (fun n => q n - (q₀ n + v)) atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q n) ((B n).region
        {u | d ≤ |u-(p+a*min 1 (exp ((b+v*a)/α - 1)))|}) ≤ exp (size n * (-δ)) := by
  refine H.single hb ⟨le_min zero_le_one (exp_pos _).le,min_le_left ..⟩ ?_ hq hd
  intro y hy he
  have h := Rate.single_log_max (c := b+v*a) hα hy he
  unfold score
  linarith

/-- Positive logarithmic coefficients. This gives the finite sheet rows
of Theorem D and the jump of size d ≥ 2 in the nested case of Theorem B. -/
theorem two_logs (H : Formula B q₀ p a (score A b α β)) (hb : BoundedPressure B)
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) :
    ∃ x ∈ Ioo (0:ℝ) (1/(1+β/α)), log x = (1+β/α)*(x-1) ∧
      Peaks B (fun n => q₀ n + offset b α β a x) (p+a*x) (p+a) := by
  let D := 1+β/α
  have hD : 1 < D := lt_add_of_pos_right _ (div_pos hβ hα)
  obtain ⟨x,hx,he,hm⟩ := Phase.coexistence hD
  have hx' := hx.2.trans ((div_lt_one (by linarith : 0 < D)).mpr hD)
  refine ⟨x,hx,he,H.peaks hb ha ⟨hx.1.le,hx'⟩ ?_⟩
  let c := D + log x + (D-1)*log (1-x)
  have eq (y : ℝ) : score A b α β y + offset b α β a x * a * y =
      A + α * Phase.objective D c y := by
    unfold score offset Phase.objective Phase.entropy c D
    field_simp
    ring
  intro y hy
  obtain ⟨hle,hiff⟩ := hm y hy
  rw [eq, eq, add_le_add_iff_left, add_right_inj, mul_right_inj' hα.ne']
  exact ⟨mul_le_mul_of_nonneg_left hle hα.le,hiff⟩

/-- Endpoints only, including the torus row α = 0. -/
theorem endpoints (H : Formula B q₀ p a (score A b α β)) (hb : BoundedPressure B)
    (ha : 0 < a) (hα : α ≤ 0) (hβ : 0 < β) :
    Peaks B (fun n => q₀ n + (-b)/a) p (p+a) := by
  have ht (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      score A b α β y + (-b)/a*a*y ≤ score A b α β 1 + (-b)/a*a*1 ∧
      (score A b α β y + (-b)/a*a*y = score A b α β 1 + (-b)/a*a*1 ↔ y = 0 ∨ y = 1) := by
    rw [div_mul_cancel₀ _ ha.ne']
    rcases hy.1.eq_or_lt with h|h
    · simp [← h, score]
    rcases hy.2.eq_or_lt with h'|h'
    · simp [h']
    have left := mul_nonneg_of_nonpos_of_nonpos hα
      (mul_neg_of_pos_of_neg h (log_neg h h')).le
    have right := mul_neg_of_pos_of_neg hβ (mul_neg_of_pos_of_neg (sub_pos.mpr h')
      (log_neg (sub_pos.mpr h') (sub_lt_self 1 h)))
    have strict : score A b α β y + (-b)*y < score A b α β 1 + (-b)*1 := by
      simp only [score, log_one, sub_self, zero_mul, mul_zero]
      linarith
    exact ⟨strict.le, iff_of_false strict.ne (not_or.mpr ⟨h.ne',h'.ne⟩)⟩
  simpa only [mul_zero, add_zero] using H.peaks hb ha (x := 0) ⟨le_rfl,one_pos⟩ ht
end Formula

/-- Finite centres, the limiting window for every continuous test, and
exponential exclusion throughout the entire real line of tilts. -/
structure CoexistenceWindow (B : ∀ n, Ensemble (n+1) (X n)) (c : ℕ → ℝ) (l h : ℝ) : Prop where
  separated : l < h
  unique : ∀ θ ∈ Ioo l h, ∀ᶠ n in atTop,
    ∃! q, (B n).eventMass q ((B n).region (Ioi θ)) = 1/2
  law : ∀ θ ∈ Ioo l h, ∃ q : ℕ → ℝ, Peaks.Half B θ q ∧
    Tendsto (fun n => q n - c n) atTop (𝓝 0) ∧
    ∀ s : ℝ, ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun n => (B n).observe (q n + s / size n) f) atTop
        (𝓝 ((f l + exp (s*(h-l))*f h)/(1+exp (s*(h-l)))))
  forbidden : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo l h →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q : ℝ,
      (B n).eventMass q ((B n).region K) ≤ exp (size n * (-δ))

theorem Peaks.window_law {c : ℕ → ℝ} {l h : ℝ} (H : Peaks B c l h) :
    CoexistenceWindow B c l h := by
  refine ⟨H.lt, fun _ ht => H.unique ht, ?_, fun _ hK hk => H.avoid hK hk⟩
  intro θ ht
  obtain ⟨q,hq⟩ := H.centers ht
  exact ⟨q,hq,H.location ht hq,H.window ht hq⟩

namespace Formula
/-- Theorem D. For m = 1 or 2 the same formula selects x_D with
D = 1 + m(r−1). Here q₀ is the reference sequence of degrees. -/
theorem finite_sheet {r m : ℝ}
    (H : Formula B q₀ p a (score 0 (r-1+1/m) (1/m) (r-1)))
    (hb : BoundedPressure B) (ha : 0 < a) (hr : 1 < r) (hm : 0 < m) :
    ∃ x ∈ Ioo (0:ℝ) (1/(1+m*(r-1))), log x = (1+m*(r-1))*(x-1) ∧
      CoexistenceWindow B (fun n => q₀ n + ((1/m)*log x+(r-1)*log (1-x))/a)
        (p+a*x) (p+a) := by
  obtain ⟨x,hx,he,hp⟩ := H.two_logs hb ha (one_div_pos.mpr hm) (sub_pos.mpr hr)
  rw [show (r-1)/(1/m) = m*(r-1) by field_simp] at hx he
  refine ⟨x,hx,he,?_⟩
  have h : offset (r-1+1/m) (1/m) (r-1) a x = ((1/m)*log x+(r-1)*log (1-x))/a := by
    unfold offset
    ring
  rw [h] at hp
  exact hp.window_law

/-- Theorem D. For the torus the two pressures are the endpoints,
and the offset is −(r−1)/a. No infinite sheet number is used. -/
theorem torus {r : ℝ} (H : Formula B q₀ p a (score 0 (r-1) 0 (r-1)))
    (hb : BoundedPressure B) (ha : 0 < a) (hr : 1 < r) :
    CoexistenceWindow B (fun n => q₀ n + (-(r-1))/a) p (p+a) :=
  (H.endpoints hb ha le_rfl (sub_pos.mpr hr)).window_law

/-- Nested competitors, d > 1. Applies also at the diamond and disc
windows once their respective entropy formulas have been obtained. -/
theorem nested {k : ℝ} (H : Formula B q₀ p a (score A k 1 (k-1)))
    (hb : BoundedPressure B) (ha : 0 < a) (hk : 1 < k) :
    ∃ x ∈ Ioo (0:ℝ) (1/k), log x = k*(x-1) ∧
      CoexistenceWindow B (fun n => q₀ n + (log x+(k-1)*log (1-x))/a)
        (p+a*x) (p+a) := by
  obtain ⟨x,hx,he,hp⟩ := H.two_logs hb ha one_pos (sub_pos.mpr hk)
  rw [show 1+(k-1)/1 = k by ring] at hx he
  have h : offset k 1 (k-1) a x = (log x+(k-1)*log (1-x))/a := by unfold offset; ring
  rw [h] at hp
  exact ⟨x,hx,he,hp.window_law⟩

/-- One cycle (k = 1), or k independently closing cycles of equal gain
u (the bowtie has k = 2). The limit is continuous even at saturation. -/
theorem independent_cycles {k u : ℝ}
    (H : Formula B q₀ p (k*u) (score A k k 0)) (hb : BoundedPressure B)
    (hk : 0 < k) (v : ℝ) {q : ℕ → ℝ}
    (hq : Tendsto (fun n => q n - (q₀ n + v)) atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q n) ((B n).region {z | d ≤ |z-(p+k*u*min 1 (exp (v*u)))|}) ≤
        exp (size n * (-δ)) := by
  have h := H.one_log hb hk v hq hd
  rwa [show (k+v*(k*u))/k-1 = v*u by field_simp; ring] at h

end Formula
end IsingGraphCovers.Ensemble
