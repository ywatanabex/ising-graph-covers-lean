module

public import IsingGraphCovers.Paper05.ComplexField

/-! Paper V, laws: field zeros and the reduced critical Hessian. -/
public section
noncomputable section
namespace IsingGraphCovers.PaperV

open DoubleCover
variable {V E : Type} (G : Graph V E) [Fintype E]

theorem activity_zero [Fintype V] [DecidableEq V] (J : E → ℝ) (h : ℂ) :
    Complex.exp (2*h) ∈ G.fieldZeros J ↔
      G.ZC (fun e => (J e : ℂ)) (fun _ => h) = 0 := by
  rw [Graph.fieldZeros, Polynomial.mem_roots (G.activity_ne_zero J),
    Polynomial.IsRoot.def, G.eval_activityC, mul_eq_zero]
  simp [Complex.exp_ne_zero]

theorem alternating_zero [Fintype V] [DecidableEq V] {M : ℕ}
    (w : Wiring (E × Fin 2) M) (J : E → ℝ) (h : ℂ) :
    Complex.exp (2*h) ∈ ((doubleCover G).lift w).fieldZeros (fun a => -J a.1.1) ↔
      ((doubleCover G).lift w).ZC (fun a => (J a.1.1 : ℂ))
        (fun a => (if a.1.2 = 0 then -1 else 1) * h) = 0 := by
  rw [activity_zero, ← antiferro_uniformC G (fun e => (J e : ℂ)) h w]
  simp [Graph.coverZC]

/-- Multiplicities are retained, even when `support` merges parallel edges. -/
def criticalForm (t : ℝ) (x y : V → ℝ) :=
  t / (1-t^2) * ∑ e, (x (G.src e) + x (G.dst e)) * (y (G.src e) + y (G.dst e))

theorem critical_identity (d t D A : ℝ) (ht : (d-1)*t = 1) :
    ((1+(d-1)*t^2)*D + t*A)/(1-t^2) = t/(1-t^2)*(d*D+A) := by
  have h : 1+(d-1)*t^2 = t*d := by linear_combination (t-1)*ht
  rw [h]; ring

theorem null_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : V → ℝ) :
    criticalForm G t x x = 0 ↔ ∀ e, x (G.src e) = -x (G.dst e) := by
  have hp : 0 < t / (1-t^2) := div_pos ht (by nlinarith)
  rw [criticalForm, mul_eq_zero, or_iff_right hp.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)]
  simp [add_eq_zero_iff_eq_neg]

theorem kernel_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : V → ℝ) :
    (∀ y, criticalForm G t x y = 0) ↔ ∀ e, x (G.src e) = -x (G.dst e) := by
  refine ⟨fun h => (null_iff G ht ht' x).mp (h x), fun h y => ?_⟩
  simp [criticalForm, h]

omit [Fintype E] in
private theorem propagate (hc : G.support.Connected) (P : V → Prop)
    (step : ∀ e, P (G.src e) ↔ P (G.dst e)) (v w : V) : P v ↔ P w := by
  obtain ⟨p⟩ := hc.preconnected v w
  induction p with
  | nil => exact Iff.rfl
  | cons h _ ih =>
    refine Iff.trans ?_ ih
    obtain ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    · exact step e
    · exact (step e).symm

def sign (c : V → Bool) (v : V) : ℝ := if c v then 1 else -1

omit [Fintype E] in
theorem sign_edge (c : V → Bool) (h : ∀ e, c (G.src e) ≠ c (G.dst e)) (e : E) :
    sign c (G.src e) = -sign c (G.dst e) := by
  have he := h e
  unfold sign
  cases ha : c (G.src e) <;> cases hb : c (G.dst e) <;> simp_all

theorem singular_iff_bipartite (hc : G.support.Connected) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    (∃ x : V → ℝ, x ≠ 0 ∧ criticalForm G t x x = 0) ↔
      ∃ c : V → Bool, ∀ e, c (G.src e) ≠ c (G.dst e) := by
  constructor
  · rintro ⟨x,hx,h⟩
    rw [null_iff G ht ht'] at h
    have hn (v : V) : x v ≠ 0 := by
      intro hv
      apply hx
      funext w
      exact (propagate G hc (fun i => x i = 0) (by intro e; simp [h e]) v w).mp hv
    refine ⟨fun v => decide (0 < x v), fun e => ?_⟩
    rcases (hn (G.dst e)).lt_or_gt with h' | h' <;> simp [h e, h', not_lt.mpr h'.le]
  · rintro ⟨c,h⟩
    refine ⟨sign c, ?_, (null_iff G ht ht' _).mpr (sign_edge G c h)⟩
    intro he
    obtain ⟨v⟩ := hc.nonempty
    have := congrFun he v
    cases hv : c v <;> simp [sign, hv] at this

theorem kernel_line (hc : G.support.Connected) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (c : V → Bool) (h : ∀ e, c (G.src e) ≠ c (G.dst e)) (x : V → ℝ) :
    (∀ y, criticalForm G t x y = 0) ↔ ∃ a : ℝ, ∀ v, x v = a * sign c v := by
  rw [kernel_iff G ht ht']
  constructor
  · intro hx
    obtain ⟨v⟩ := hc.nonempty
    refine ⟨x v * sign c v, fun w => ?_⟩
    apply (propagate G hc (fun i => x i = x v * sign c v * sign c i) ?_ v w).mp
    · cases hv : c v <;> simp [sign, hv]
    · intro e
      simp only [hx e, sign_edge G c h e, mul_neg, neg_inj]
  · rintro ⟨a,ha⟩ e
    rw [ha, ha, sign_edge G c h e, mul_neg]

end IsingGraphCovers.PaperV
