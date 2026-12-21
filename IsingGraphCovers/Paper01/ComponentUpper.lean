module
public import IsingGraphCovers.Paper01.ComponentKernel

/-! The coefficient upper bound from the pointed recurrence. After exponential
rescaling, the cumulative coefficient sum is bounded by a binomial coefficient. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}
namespace Types
variable (T : Types I)

def small (D : ℕ) := (Finset.range (D+1)).biUnion T.block

theorem mem_small (i : I) (D : ℕ) : i ∈ T.small D ↔ T.d i ≤ D := by
  simp [small,T.mem]

/-- An upper bound on the shifted connected terms. The possible excess
in (t-s)Δ over v is confined to bounded component sizes. -/
theorem blocks {t s v ε : ℝ} (he : 0 ≤ ε) (h : T.DiagonalBound s ε) (hv : ∀ i, T.line t i ≤ v)
    (tail : ∃ D : ℕ, ∀ i, D < T.d i → (t-s)*T.Δ i ≤ v) :
    ∃ C : ℝ, ∀ N d : ℕ, 1 ≤ d → d ≤ N →
      (d:ℝ)*T.B t N d ≤ N * exp (((v+ε)*log N + C)*d) := by
  obtain ⟨D,hD⟩ := tail
  let f (i) := ((t-s)*T.Δ i-v)*log (T.d i)
  let K := ∑ i ∈ T.small D, |f i|
  have bd (i) : f i ≤ K := by
    by_cases hd : D < T.d i
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hD i hd))
        (log_nonneg (by exact_mod_cast T.degree i))).trans
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j|)
      (fun _ _ => abs_nonneg _) ((T.mem_small i D).mpr (le_of_not_gt hd)))
  obtain ⟨C,_,hc⟩ := h
  refine ⟨C+K,fun N d hd hn => ?_⟩
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have np : 0 < (N:ℝ) := by exact_mod_cast hd.trans hn
  let A := (v*log N+K)*d
  calc
    _ ≤ N * exp A * T.B s d d := by
      unfold B
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have e := (T.mem i _).mp hi
      have g := hv i
      unfold line fee at g
      rw [e] at g
      have l : (t*T.Δ i-T.b-v)*(d:ℝ) ≤ 1 :=
        (le_div_iff₀ dp).mp (by linarith)
      have k := bd i
      unfold f at k
      rw [e] at k
      unfold term
      rw [e]
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_mul dp.ne' (exp_pos _).ne',log_exp,
        log_mul (by positivity) (exp_pos _).ne',log_mul np.ne' (exp_pos _).ne',log_exp,log_exp]
      unfold A
      linarith [mul_le_mul_of_nonneg_right k dp.le,mul_le_mul_of_nonneg_right l
        (sub_nonneg.mpr (log_le_log dp (Nat.cast_le.mpr hn)))]
    _ ≤ N * exp A * exp ((ε*log N+C)*d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hc d hd).trans (exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right (add_le_add_left
        (mul_le_mul_of_nonneg_left (log_le_log dp (Nat.cast_le.mpr hn)) he) _) dp.le
    _ = _ := by rw [mul_assoc,← exp_add]; unfold A; ring_nf

private theorem hockey (N m : ℕ) :
    (∑ j ∈ Finset.range (m+1), ((N+j).choose j:ℝ)) = (N+m+1).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,← Nat.add_assoc, Nat.choose_succ_succ' (N+m+1) m,Nat.cast_add]

theorem coefficient (P : Partition T) (t : ℝ) {N : ℕ} (A : ℝ)
    (bound : ∀ d : ℕ, 1 ≤ d → d ≤ N → (d:ℝ)*T.B t N d ≤ N * exp (A*d))
    (m : ℕ) (hm : m ≤ N) :
    P.Z t N m ≤ ((N+m).choose m:ℝ) * exp (A*m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [P.zero]
    | succ m =>
      have hm' : 0 < ((m+1:ℕ):ℝ) := by positivity
      apply le_of_mul_le_mul_left _ hm'
      rw [P.point t N (m+1) (by omega)]
      calc
        _ ≤ ∑ j ∈ Finset.range (m+1), (N:ℝ)*((N+j).choose j:ℝ)*exp (A*((m+1:ℕ):ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_range.mp hj
          refine (mul_le_mul (bound (m+1-j) (by omega) (by omega))
            (ih j hj (by omega)) (P.pos ..).le (by positivity)).trans ?_
          have e : A*((m+1:ℕ):ℝ) = A*((m+1-j:ℕ):ℝ) + A*j := by
            rw [← mul_add,← Nat.cast_add,Nat.sub_add_cancel hj.le]
          rw [e,exp_add]
          exact le_of_eq (by ring)
        _ ≤ _ := by
          rw [← Finset.sum_mul,← Finset.mul_sum,hockey,← mul_assoc ((↑(m+1:ℕ)):ℝ)]
          apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
          rw [Nat.add_succ N m, mul_comm ((↑(m+1:ℕ)):ℝ)]
          exact_mod_cast (show N * (N+m+1).choose m ≤ (N+m+1).choose (m+1) * (m+1) by
            rw [Nat.choose_succ_right_eq,mul_comm N]
            exact Nat.mul_le_mul_left _ (by omega))

end Types
end IsingGraphCovers.PhaseDiagram
