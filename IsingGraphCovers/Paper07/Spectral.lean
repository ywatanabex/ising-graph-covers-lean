module

public import IsingGraphCovers.Paper07.Cover
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! The comparison matrix in (W). We use the complex spectrum and the maximum
absolute row sum norm. A finite geometric sum suffices for a strict supersolution. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open Matrix Filter Finset BP
open scoped Matrix.Norms.Operator

variable {V E : Type} [Fintype V] [DecidableEq V]

/-- Complex spectral radius of a finite real matrix. -/
def radius (A : Matrix V V ℝ) := spectralRadius ℂ (Complex.ofRealHom.mapMatrix A)

private theorem pow_nonneg_entries (A : Matrix V V ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (n : ℕ) (i j : V) : 0 ≤ (A ^ n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ha i k) (ih k)

private theorem norm_complex_rows (A : Matrix V V ℝ) (ha : ∀ i j, 0 ≤ A i j) :
    ‖Complex.ofRealHom.mapMatrix A‖₊ =
      univ.sup (fun i => ((A *ᵥ 1) i).toNNReal) := by
  rw [linfty_opNNNorm_def]
  apply sup_congr rfl
  intro i _
  have h : 0 ≤ ∑ j, A i j := sum_nonneg fun j _ => ha i j
  apply NNReal.eq
  simp only [NNReal.coe_sum, coe_nnNorm, mulVec, dotProduct,
    Pi.one_apply, mul_one, Real.coe_toNNReal _ h]
  exact sum_congr rfl fun j _ => (Complex.norm_real _).trans (Real.norm_of_nonneg (ha i j))

/-- The finite potential 1 + A1 + ... + A^(n-1)1 works once all row sums
of A^n are strictly less than one. No irreducibility is necessary. -/
theorem supersolution_of_radius_lt_one (A : Matrix V V ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hr : radius A < 1) :
    ∃ p : V → ℝ, (∀ i, 0 < p i) ∧ ∀ i, (A *ᵥ p) i < p i := by
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius
      (Complex.ofRealHom.mapMatrix A)).eventually (gt_mem_nhds hr))).exists
  have hnorm : ‖Complex.ofRealHom.mapMatrix (A ^ n)‖₊ < 1 := by
    rw [map_pow]
    change ‖Complex.ofRealHom.mapMatrix A ^ n‖ < (1 : ℝ)
    exact lt_of_not_ge fun hh => (ENNReal.ofReal_lt_one.mp h).not_ge
      (Real.one_le_rpow hh (by positivity))
  rw [norm_complex_rows _ (pow_nonneg_entries A ha n)] at hnorm
  let u := fun m : ℕ => (A ^ m) *ᵥ (1 : V → ℝ)
  have hsmall (i : V) : u n i < 1 := by
    have h' : (u n i).toNNReal < 1 :=
      (le_sup (f := fun v => (u n v).toNNReal) (mem_univ i)).trans_lt hnorm
    exact (Real.le_coe_toNNReal _).trans_lt (by exact_mod_cast h')
  have hu : u 0 = 1 := by simp [u]
  let p := ∑ m ∈ range n, u m
  refine ⟨p, fun i => ?_, fun i => ?_⟩
  · dsimp only [p]
    rw [Finset.sum_apply]
    apply sum_pos' _ ⟨0, mem_range.mpr hn, by simp [hu]⟩
    exact fun m _ => sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg_entries A ha m i j) (by simp)
  · have htel : A *ᵥ p + u 0 = p + u n := by
      have hs (m : ℕ) : A *ᵥ u m = u (m+1) := by simp [u, pow_succ', mulVec_mulVec]
      dsimp only [p]
      rw [mulVec_sum, ← sum_range_succ]
      simp only [hs, sum_range_succ' u n]
    have hrow := congrFun htel i
    rw [Pi.add_apply, Pi.add_apply, hu, Pi.one_apply] at hrow
    linarith [hsmall i]

variable (G : Graph V E) [Fintype E]

/-- Row i receives t/(1-t²) from the opposite endpoint and t²/(1-t²)
from i itself for each incident edge. Parallel edges contribute separately. -/
def comparison (t : E → ℝ) : Matrix V V ℝ := Matrix.of fun i j =>
  ∑ d ∈ incoming G i,
    ((if tail G d = j then t d.1 else 0) +
      (if head G d = j then (t d.1)^2 else 0)) / (1 - (t d.1)^2)

omit [Fintype V] in
theorem comparison_diag (t : E → ℝ) (i : V) :
    comparison G t i i = ∑ d ∈ incoming G i, (t d.1)^2 / (1 - (t d.1)^2) := by
  apply sum_congr rfl
  intro d hd
  have hh := (mem_filter.mp hd).2
  have hne : tail G d ≠ head G d := by
    rcases d with ⟨e,s⟩
    cases s <;> simp [tail, rev, head, G.loopless e, (G.loopless e).symm]
  rw [ite_eq_right (hne.trans_eq hh), ite_eq_left hh, zero_add]

omit [Fintype V] in
theorem comparison_offDiag (t : E → ℝ) {i j : V} (hij : i ≠ j) :
    comparison G t i j =
      ∑ d ∈ (incoming G i).filter (fun d => tail G d = j), t d.1 / (1 - (t d.1)^2) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro d hd
  have hh : head G d ≠ j := ((mem_filter.mp hd).2).trans_ne hij
  rw [ite_eq_right hh, add_zero]
  split <;> simp

theorem comparison_mulVec (t : E → ℝ) (p : V → ℝ) (i : V) :
    (comparison G t *ᵥ p) i = ∑ d ∈ incoming G i, edgeWeight G t p d := by
  simp only [mulVec, dotProduct, comparison, of_apply, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp only [div_mul_eq_mul_div, add_mul, ite_mul, zero_mul, ← sum_div, sum_add_distrib]
  simp [edgeWeight]

omit [Fintype V] in
theorem comparison_nonneg {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (hlt : ∀ e, t e < 1)
    (i j : V) : 0 ≤ comparison G t i j := by
  refine sum_nonneg fun d _ => div_nonneg (add_nonneg ?_ ?_) ?_
  · split <;> simp [ht]
  · split <;> positivity
  · nlinarith [ht d.1, hlt d.1]

theorem weak_of_spectral_radius {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (hlt : ∀ e, t e < 1)
    (hr : radius (comparison G t) < 1) : Weak G t := by
  obtain ⟨p, hp, h⟩ := supersolution_of_radius_lt_one _
    (comparison_nonneg G ht hlt) hr
  exact ⟨p, hp, fun i => (comparison_mulVec G t p i).symm.trans_lt (h i)⟩

variable {M : ℕ}

theorem comparison_lift (t : E → ℝ) (w : Wiring E M) (p : V → ℝ) (i : V × Fin M) :
    (comparison (G.lift w) (fun e => t e.1) *ᵥ (fun j => p j.1)) i =
      (comparison G t *ᵥ p) i.1 := by
  rw [comparison_mulVec, comparison_mulVec, ← sum_coe_sort, ← sum_coe_sort (incoming G i.1)]
  apply Fintype.sum_equiv (incomingEquiv G w i)
  rintro ⟨⟨⟨e,j⟩,s⟩,hd⟩
  cases s <;> rfl

/-- A nonempty lift preserves the comparison radius, even for disconnected covers. -/
theorem radius_lift [NeZero M] {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (hlt : ∀ e, t e < 1)
    (w : Wiring E M) :
    radius (comparison (G.lift w) fun e => t e.1) = radius (comparison G t) := by
  let A := comparison G t
  let H := comparison (G.lift w) (fun e => t e.1)
  have hrow (n : ℕ) : H ^ n *ᵥ 1 = fun i => (A ^ n *ᵥ 1) i.1 := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec, ih, ← mulVec_mulVec]
      exact funext (comparison_lift G t w _)
  unfold radius
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
  congr 1
  apply gelfandRadius_eq_of_norm_pow_eq
  intro n
  rw [← map_pow, ← map_pow, ← coe_nnNorm, ← coe_nnNorm,
      norm_complex_rows _ (pow_nonneg_entries H (comparison_nonneg (G.lift w)
        (t := fun e => t e.1) (fun e => ht _) (fun e => hlt _)) n),
      norm_complex_rows _ (pow_nonneg_entries A (comparison_nonneg G ht hlt) n), hrow n]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun i _ => le_sup (f := fun j => ((A ^ n *ᵥ 1) j).toNNReal) (mem_univ i.1)
  · exact Finset.sup_le fun i _ => le_sup (f := fun j : V × Fin M => ((A ^ n *ᵥ 1) j.1).toNNReal)
      (mem_univ (i, 0))

end IsingGraphCovers.PaperVII
