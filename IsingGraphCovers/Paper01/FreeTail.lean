module
public import IsingGraphCovers.Paper01.ExponentialTransfer
public import IsingGraphCovers.Paper01.SheetCount

/-! Condition on the exact fixed set. Its combinatorial weight cancels
in a comparison with the tilted mass of the same fibre. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology Classical

variable {D : Type} [Fintype D] [DecidableEq D] {M m : ℕ}

private theorem fiber (f : Wiring D M → ℝ) (S : Finset (Fin M)) :
    (∑ w with fixed w = S, f w) =
      ∑ t ∈ free D (M-S.card), f (extend (complement S) t) := by
  symm
  refine Finset.sum_bij (fun t _ => extend (complement S) t)
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (exact_set ..).mpr ht⟩)
    (fun _ _ _ _ h => ext_inj _ h) ?_ (fun _ _ => rfl)
  intro w hw
  have he := (Finset.mem_filter.mp hw).2
  obtain ⟨t,rfl⟩ := ext_surj (complement S) w
    (fun i hi => (mem_fixed ..).mp (he.symm ▸ hi))
  exact ⟨t,(exact_set ..).mp he,rfl⟩

theorem compare_fibers (f g : Wiring D M → ℝ)
    (h : ∀ S : Finset (Fin M),
      mean (free D (M-S.card)) (fun t => f (extend (complement S) t)) ≤
      mean (free D (M-S.card)) (fun t => g (extend (complement S) t))) :
    mean Finset.univ f ≤ mean Finset.univ g := by
  unfold mean
  apply div_le_div_of_nonneg_right _ (denom_pos ..).le
  rw [← Finset.sum_fiberwise _ fixed,← Finset.sum_fiberwise _ fixed g]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [fiber,fiber]
  exact (div_le_div_iff_of_pos_right (denom_pos ..)).mp (h S)

variable {v : ∀ m, Wiring D m → ℝ} {θ : ℝ}

private theorem small_free (hm : m < 2) (t : Wiring D m) (ht : t ∈ free D m) : m = 0 := by
  by_contra hn
  have : m = 1 := by omega
  subst m
  have hh := (Finset.mem_filter.mp ht).2
  have h0 : (0 : Fin 1) ∈ fixed t := (mem_fixed ..).mpr fun _ => Subsingleton.elim ..
  simp [hh] at h0

theorem free_tail (hr : 2 ≤ Fintype.card D) (hu : Uniform v θ)
    (hs : ∀ (m : ℕ) t, v m t ∈ Icc 0 (m:ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ K : ℝ, 0 ≤ K → ∀ m ≤ n+1, ∀ Q : ℝ, 0 ≤ Q →
      K+2 ≤ (θ * log (size n) - Q)*δ →
      mean (free D m) (fun t => if δ ≤ |v m t / size n| then exp (Q*v m t) else 0) ≤
      exp (size n * -K) * moment v m Q := by
  filter_upwards [hu 1 one_pos,(tendsto_log_atTop.comp size_atTop).eventually
    (eventually_ge_atTop 1), size_atTop.eventually (eventually_ge_atTop (log 2))]
    with n hU hlog h2 K hK m hm Q hq gap
  change 1 ≤ log (size n) at hlog
  have hp := size_pos n
  have nonneg : 0 ≤ moment v m Q :=
    div_nonneg (Finset.sum_nonneg fun _ _ => (exp_pos _).le) (denom_pos ..).le
  by_cases ht : 2 ≤ m
  · have half : 1/2 ≤ moment v m Q :=
      (free_half hr ht).trans (mean_mono _ fun t _ =>
        Real.one_le_exp_iff.mpr (mul_nonneg hq (hs m t).1))
    let B := exp (size n * (-(K+2)))
    refine le_trans (b := B * moment v m (θ * log (size n))) ?_ ?_
    · conv_rhs => rw [moment,mean,← mul_div_assoc,Finset.mul_sum,← mean]
      refine mean_mono _ fun t _ => ?_
      split
      next h =>
        rw [abs_of_nonneg (div_nonneg (hs m t).1 hp.le),le_div_iff₀ hp] at h
        unfold B
        rw [← exp_add,exp_le_exp]
        have hθ : 0 ≤ θ*log (size n)-Q :=
          nonneg_of_mul_nonneg_left ((show 0 ≤ K+2 by linarith).trans gap) hd
        linarith [mul_le_mul_of_nonneg_left h hθ,mul_le_mul_of_nonneg_right gap hp.le]
      next => exact mul_nonneg (exp_pos _).le (exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (hU m hm) (exp_pos _).le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left half (exp_pos _).le))
    rw [← exp_add,one_div,← exp_log (by norm_num : (0:ℝ)<2),← exp_neg,← exp_add,exp_le_exp]
    have hh : 1 * size n / log (size n) ≤ size n :=
      (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    rw [exp_log (by norm_num : (0:ℝ)<2)]
    linarith
  refine le_trans (b := 0) ?_ (mul_nonneg (exp_pos _).le nonneg)
  refine mean_bound _ le_rfl fun t h => ?_
  have he := small_free (lt_of_not_ge ht) t h
  have ht' := hs m t
  have hz : (m:ℝ) = 0 := by exact_mod_cast he
  rw [hz] at ht'
  simp [le_antisymm ht'.2 ht'.1,hd.not_ge]

end IsingGraphCovers.Residual
