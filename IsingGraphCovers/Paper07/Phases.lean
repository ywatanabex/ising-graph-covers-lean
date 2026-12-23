module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Paper VII, Theorem E. Real inverse-power sums, ordered tree, chain, base.
The finite-cover identity of Lemma 5.9 and the local-limit inputs are hypotheses. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
namespace Phases
open Filter Topology Finset

abbrev Spectrum := ℕ → ℝ

def cycleWeight {V E : Type*} (incident : V → Finset E) (J : E → ℝ)
    (vertices : Finset V) (edges : Finset E) : ℝ :=
  (∏ v ∈ vertices, ∏ e ∈ incident v, Real.exp (-2 * J e)) *
    ∏ e ∈ edges, (Real.exp (4 * J e) - 1)

theorem cycleWeight_pos {V E : Type*} (incident : V → Finset E) {J : E → ℝ}
    (hJ : ∀ e, 0 < J e) (vertices : Finset V) (edges : Finset E) :
    0 < cycleWeight incident J vertices edges := by
  refine mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => Real.exp_pos _) ?_
  exact prod_pos fun e _ => sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (hJ e)))

/-- Cycle 0 is the path closed by the weak edge; 1 and 2 lie in F. -/
def lengthAt (g L : ℕ) (i : Fin 3) := if i = 0 then L + 1 else g

def FirstReturn (g L n : ℕ) (w close : Fin 3 → ℝ) (H G : Spectrum) : Prop :=
  ∀ k : ℕ, 0 < k → (∀ i, lengthAt g L i < k → close i = 1) →
    (∀ j, j < k → H j = G j) ∧
    H k - G k = (k : ℝ) / n *
      ∑ i, if lengthAt g L i = k then (1 - close i) * w i else 0

structure Separation (T C G : Spectrum) (g k : ℕ) : Prop where
  short : ∀ j, j < g → T j = C j
  internal : C g = G g
  first : C g < T g
  below : ∀ j, j < k → C j = G j
  second : G k < C k

variable {T C G : Spectrum} {g k L n : ℕ}

theorem first_differences (hg : 0 < g) (hL : g < L + 1) (hn : 0 < n)
    (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (H R : ℕ → Spectrum) (a b : ℕ → Fin 3 → ℝ)
    (hH : ∀ m, FirstReturn g L n w (a m) (H m) G)
    (hR : ∀ m, FirstReturn g L n w (b m) (R m) G)
    (ha : ∀ i, i ≠ 0 → Tendsto (fun m => a m i) atTop (𝓝 0))
    (hb : ∀ m i, b m i = if i = 0 then 0 else 1)
    (hT : ∀ j, Tendsto (fun m => H m j) atTop (𝓝 (T j)))
    (hC : ∀ j, Tendsto (fun m => R m j) atTop (𝓝 (C j))) :
    Separation T C G g (L+1) ∧
    T g - C g = (g : ℝ) / n * (w 1 + w 2) ∧
    C (L+1) - G (L+1) = ((L+1 : ℕ) : ℝ) / n * w 0 := by
  have ht (m) := hH m g hg (by
    intro i hi
    unfold lengthAt at hi
    split at hi <;> omega)
  have hc (m) := hR m (L+1) (Nat.succ_pos _) (by
    intro i hi
    rw [hb, ite_eq_right]
    intro e
    simp [lengthAt, e] at hi)
  have agree (j) (hj : j < L+1) : C j = G j :=
    tendsto_nhds_unique (hC j) (tendsto_const_nhds.congr' (.of_forall fun m =>
      ((hc m).1 j hj).symm))
  have outer : C (L+1) - G (L+1) = ((L+1 : ℕ) : ℝ) / n * w 0 := by
    refine tendsto_nhds_unique ((hC _).sub_const _) (tendsto_const_nhds.congr'
      (.of_forall fun m => ?_))
    simpa [Fin.sum_univ_succ, lengthAt, hb, hL.ne] using (hc m).2.symm
  have inner : T g - C g = (g : ℝ) / n * (w 1 + w 2) := by
    rw [agree g hL]
    have lim := (((ha 1 (by decide)).const_sub 1).mul_const (w 1) |>.add
      (((ha 2 (by decide)).const_sub 1).mul_const (w 2))).const_mul ((g : ℝ) / n)
    simp only [sub_zero, one_mul] at lim
    refine tendsto_nhds_unique ((hT g).sub_const _) (lim.congr' (.of_forall fun m => ?_))
    simpa [Fin.sum_univ_succ, lengthAt, hL.ne'] using (ht m).2.symm
  refine ⟨⟨?_, agree g hL, sub_pos.mp ?_, agree, sub_pos.mp ?_⟩, inner, outer⟩
  · intro j hj
    rw [agree j (hj.trans hL)]
    exact tendsto_nhds_unique (hT j) (tendsto_const_nhds.congr' (.of_forall fun m =>
      ((ht m).1 j hj).symm))
  · rw [inner]
    exact mul_pos (div_pos (by exact_mod_cast hg) (by exact_mod_cast hn)) (add_pos (hw 1) (hw 2))
  · rw [outer]
    exact mul_pos (div_pos (by positivity) (by exact_mod_cast hn)) (hw 0)

def mix (T C G : Spectrum) (a b c : ℝ) : Spectrum :=
  fun j => a * T j + b * C j + c * G j

def treeShare (T C : Spectrum) (g : ℕ) (u : ℝ) : ℝ :=
  (u - C g) / (T g - C g)

def baseShare (T C G : Spectrum) (g k : ℕ) (u v : ℝ) : ℝ :=
  (C k - v + treeShare T C g u * (T k - C k)) / (C k - G k)

/-- No sign restriction on the affine weights, nor on the tree's k-th coefficient. -/
theorem recover (h : Separation T C G g k) {a b c : ℝ} (hs : a + b + c = 1) :
    let M := mix T C G a b c
    treeShare T C g (M g) = a ∧ baseShare T C G g k (M g) (M k) = c ∧
      1 - treeShare T C g (M g) - baseShare T C G g k (M g) (M k) = b := by
  dsimp only
  have ht : treeShare T C g (mix T C G a b c g) = a := by
    apply (div_eq_iff (sub_pos.mpr h.first).ne').2
    unfold mix
    rw [← h.internal]
    linear_combination C g * hs
  have hb : baseShare T C G g k (mix T C G a b c g) (mix T C G a b c k) = c := by
    unfold baseShare
    rw [ht]
    apply (div_eq_iff (sub_pos.mpr h.second).ne').2
    unfold mix
    linear_combination -C k * hs
  exact ⟨ht, hb, by rw [ht, hb]; linarith⟩

theorem unique_weights (h : Separation T C G g k) {a b c d e f : ℝ}
    (hs : a + b + c = 1) (hs' : d + e + f = 1)
    (hu : mix T C G a b c g = mix T C G d e f g)
    (hv : mix T C G a b c k = mix T C G d e f k) :
    a = d ∧ b = e ∧ c = f := by
  have h₁ := recover h hs
  dsimp only at h₁
  rw [hu, hv] at h₁
  have h₂ := recover h hs'
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.2.symm.trans h₂.2.2, h₁.2.1.symm.trans h₂.2.1⟩

/-- Works also for laws in any real module with linear moment functionals. -/
theorem affine_independent {V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Fin 3 → V) (moment : ℕ → V →ₗ[ℝ] ℝ)
    (h : Separation (fun j => moment j (p 0)) (fun j => moment j (p 1))
      (fun j => moment j (p 2)) g k) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hz
  rw [weightedVSub_eq_linear_combination _ hw] at hz
  simp [Fin.sum_univ_succ] at hw hz
  change w 0 + (w 1 + w 2) = 0 at hw
  change w 0 • p 0 + (w 1 • p 1 + w 2 • p 2) = 0 at hz
  have obs (j) := congrArg (moment j) hz
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at obs
  have ht : w 0 * (moment g (p 0) - moment g (p 1)) = 0 := by
    have e := obs g
    rw [← h.internal] at e
    linear_combination e - moment g (p 1) * hw
  have ha := (mul_eq_zero.mp ht).resolve_right (sub_pos.mpr h.first).ne'
  have hb : w 2 * (moment k (p 1) - moment k (p 2)) = 0 := by
    linear_combination moment k (p 1) * hw - obs k + (moment k (p 0) - moment k (p 1)) * ha
  have hc := (mul_eq_zero.mp hb).resolve_right (sub_pos.mpr h.second).ne'
  intro i
  fin_cases i
  · exact ha
  · change w 1 = 0
    linarith
  · exact hc

/-- Coordinatewise stability for arbitrary additive measurement errors. -/
theorem stability (h : Separation T C G g k) (u v u' v' : ℝ) :
    |treeShare T C g u - treeShare T C g u'| = |u - u'| / (T g - C g) ∧
    |baseShare T C G g k u v - baseShare T C G g k u' v'| ≤
      (|v - v'| + |u - u'| / (T g - C g) * |T k - C k|) / (C k - G k) := by
  have ht : |treeShare T C g u - treeShare T C g u'| = |u - u'| / (T g - C g) := by
    unfold treeShare
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (sub_pos.mpr h.first)]
  refine ⟨ht, ?_⟩
  unfold baseShare
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr h.second), add_sub_add_comm,
    sub_sub_sub_cancel_left, ← sub_mul]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr h.second).le
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm v' v, abs_mul, ht]

def windowShare (B y : ℝ) := min 1 (Real.exp (B * y))

theorem breakpoint {B : ℝ} (hB : 0 < B) :
    windowShare B (-1 / B) = Real.exp (-1) := by
  unfold windowShare
  rw [mul_div_cancel₀ _ hB.ne']
  exact min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))

/-- Deterministic limit transfer. D is the fixed-point fraction and r the number of
rings per sheet. The last input is the real-count identity after normalization. -/
theorem last_window {D r X E : ℕ → ℝ} {M : ℕ → Spectrum} {x ξ : ℝ}
    (hD : Tendsto D atTop (𝓝 x))
    (hr : Tendsto (fun m => r m - D m) atTop (𝓝 0))
    (hM : ∀ j, Tendsto (fun m => M m j - ((1 - D m) * C j + D m * G j)) atTop (𝓝 0))
    (hX : Tendsto (fun m => X m - ((1 - D m) * ξ + D m)) atTop (𝓝 0))
    (hE : ∀ m, E m = 2 + r m) :
    (∀ j, Tendsto (fun m => M m j) atTop (𝓝 ((1 - x) * C j + x * G j))) ∧
    Tendsto X atTop (𝓝 (ξ + (1 - ξ) * x)) ∧ Tendsto E atTop (𝓝 (2 + x)) := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simpa using (hM j).add (((hD.const_sub 1).mul_const (C j)).add (hD.mul_const (G j)))
  · rw [show ξ + (1 - ξ) * x = (1 - x) * ξ + x by ring]
    simpa using hX.add (((hD.const_sub 1).mul_const ξ).add hD)
  · have lim : Tendsto r atTop (𝓝 x) := by simpa using hr.add hD
    exact (lim.const_add 2).congr' (.of_forall fun m => (hE m).symm)

theorem window_readout (h : Separation T C G g k) (x : ℝ) :
    let M := fun j => (1 - x) * C j + x * G j
    M g = C g ∧ (C k - M k) / (C k - G k) = x ∧
      2 + (C k - M k) / (C k - G k) = 2 + x := by
  dsimp only
  have e : (C k - ((1 - x) * C k + x * G k)) / (C k - G k) = x := by
    apply (div_eq_iff (sub_pos.mpr h.second).ne').2
    ring
  exact ⟨by rw [h.internal]; ring, e, by rw [e]⟩

end Phases
end IsingGraphCovers.PaperVII
