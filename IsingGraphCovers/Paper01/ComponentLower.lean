module
public import IsingGraphCovers.Paper01.ComponentUpper

/-! Repeating one type and filling the remainder with one-sheet components.
Both bounds hold for all sheet counts, including nonmultiples of the degree. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}
namespace Types
variable (T : Types I)

variable {T} (P : Partition T)

theorem step {t : ℝ} {N m : ℕ} (i : I) (hi : T.d i ≤ m) (hm : m ≤ N) :
    T.line t i * T.d i * log N - T.cost i + log (P.Z t N (m-T.d i)) ≤ log (P.Z t N m) := by
  have h := T.degree i
  have pos : 0 < (N:ℝ) := by exact_mod_cast h.trans (hi.trans hm)
  have pos' : 0 < (m:ℝ) := by exact_mod_cast h.trans hi
  have bound : T.term t N i * P.Z t N (m-T.d i) ≤ N * P.Z t N m := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (P.pos t N m).le)
    rw [P.point _ _ m (h.trans hi)]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      ((m-j:ℕ):ℝ) * T.B t N (m-j) * P.Z t N j) ?_
      (Finset.mem_range.mpr (show m-T.d i < m by omega)))
    · rw [Nat.sub_sub_self hi]
      have a := T.individual t N i
      exact mul_le_mul_of_nonneg_right (a.trans (le_mul_of_one_le_left
        ((exp_pos _).le.trans a) (by exact_mod_cast h))) (P.pos ..).le
    exact fun j _ => mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => (exp_pos _).le)) (P.pos ..).le
  have le := log_le_log (mul_pos (exp_pos _) (P.pos ..)) bound
  rw [log_mul (exp_pos _).ne' (P.pos ..).ne',log_exp,log_mul pos.ne' (P.pos ..).ne'] at le
  have eq : T.line t i * T.d i = (t*T.Δ i-T.b) * T.d i - 1 := by
    have := (T.dp i).ne'
    unfold line fee
    field_simp
    ring
  rw [eq]
  linarith

theorem fill {t : ℝ} {N : ℕ} (m : ℕ) (hm : m ≤ N) :
    (T.line t T.one*log N-T.cost T.one)*m ≤ log (P.Z t N m) := by
  induction m with
  | zero => simp [P.zero]
  | succ m ih =>
    have H := step P (t := t) T.one (by rw [T.base];omega) hm
    rw [T.base,Nat.cast_one,mul_one,Nat.succ_sub_one] at H
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

theorem repeat_type (t : ℝ) (i : I) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (T.line t i * log N - C)*N ≤ log (P.Z t N N) := by
  let A := |T.cost i| + |T.cost T.one|
  let B := |T.line t i - T.line t T.one| * T.d i
  have a : T.cost T.one ≤ A := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have b : T.cost i ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨A+B,fun N hn => ?_⟩
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have lg := log_nonneg hp
  have aux (m : ℕ) (hm : m ≤ N) :
      (T.line t i*log N-A)*m - B*log N ≤ log (P.Z t N m) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hi : T.d i ≤ m
      · have hd := T.degree i
        have prev := ih (m-T.d i) (by omega) (by omega)
        rw [Nat.cast_sub hi] at prev
        linarith [step P (t := t) i hi hm,
          mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ T.d i by exact_mod_cast hd) ha]
      have h : (T.line t i - T.line t T.one)*m ≤ B := by
        unfold B
        exact mul_le_mul (le_abs_self _) (Nat.cast_le.mpr (by omega)) (by positivity) (abs_nonneg _)
      linarith [fill P (t := t) m hm,mul_le_mul_of_nonneg_right h lg,
        mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) m)]
  linarith [aux N le_rfl,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (lt_of_lt_of_le zero_lt_one hp)) hb]

theorem upper_slack {t s v ε : ℝ} (he : 0 ≤ ε) (h : T.DiagonalBound s ε) (hv : ∀ i, T.line t i ≤ v)
    (tail : ∃ D : ℕ, ∀ i, D < T.d i → (t-s)*T.Δ i ≤ v) :
    ∃ C : ℝ, ∀ N : ℕ, log (P.Z t N N) ≤ ((v+ε) * log N + C)*N := by
  obtain ⟨C,bd⟩ := T.blocks he h hv tail
  refine ⟨C+2*log 2,fun N => ?_⟩
  have e := T.coefficient P t _ (bd N) N le_rfl
  have l := log_le_log (P.pos ..) (e.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_two_pow _ _)) (exp_pos _).le))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_pow,Nat.cast_add] at l
  linarith

theorem upper {t s v : ℝ} (h : T.Cold s) (hv : ∀ i, T.line t i ≤ v)
    (tail : ∃ D : ℕ, ∀ i, D < T.d i → (t-s)*T.Δ i ≤ v) :
    ∃ C : ℝ, ∀ N : ℕ, log (P.Z t N N) ≤ (v * log N + C)*N := by
  have b : T.DiagonalBound s 0 := by simpa [DiagonalBound,Cold] using h
  simpa only [add_zero] using upper_slack P le_rfl b hv tail

end Types
end IsingGraphCovers.PhaseDiagram
