module

public import IsingGraphCovers.Paper07.Window
public import Mathlib.GroupTheory.Perm.Centralizer

/-! Exact cycle-type sums and a Poisson bound for the nontrivial cycles.
Mathlib's cycle type omits fixed points, which we keep separate. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII.Cycles
open Real Finset Equiv Perm
open scoped Classical

abbrev Shape := Multiset ℕ
def types (n : ℕ) : Finset Shape := univ.image (fun σ : Perm (Fin n) => σ.cycleType)
def fixed (n : ℕ) (s : Shape) := n - s.sum
def A (p : ℝ) (j : ℕ) := log (1 + p ^ j)
def term (y : ℝ) (m : ℕ) := m * y - log m.factorial

/-- Log of the weight of one permutation. -/
def logWeight (n : ℕ) (p a : ℝ) (s : Shape) :=
  (fixed n s : ℝ) * (a * A p 1) +
    ∑ j ∈ s.toFinset, (s.count j : ℝ) * (a * A p j)

/-- Log of its entire type's contribution to the uniform expectation. -/
def score (n : ℕ) (p a : ℝ) (s : Shape) :=
  term (a * A p 1) (fixed n s) +
    ∑ j ∈ s.toFinset, term (a * A p j - log j) (s.count j)

def Z (n : ℕ) (p a : ℝ) := ∑ s ∈ types n, exp (score n p a s)

variable {n : ℕ} {s : Shape}

theorem mem_types : s ∈ types n ↔ s.sum ≤ n ∧ ∀ i ∈ s, 2 ≤ i := by
  simp only [types, mem_image, mem_univ, true_and, exists_with_cycleType_iff,
    Fintype.card_fin]

theorem length_bounds (hs : s ∈ types n) {j : ℕ} (hj : j ∈ s.toFinset) :
    2 ≤ j ∧ j ≤ n :=
  ⟨(mem_types.mp hs).2 _ (Multiset.mem_toFinset.mp hj),
   (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp hj)).trans (mem_types.mp hs).1⟩

theorem size_eq (hs : s ∈ types n) : (fixed n s : ℝ) + s.sum = n := by
  exact_mod_cast Nat.sub_add_cancel (mem_types.mp hs).1

theorem sum_lengths (s : Shape) :
    ∑ j ∈ s.toFinset, (s.count j : ℝ) * j = s.sum := by
  exact_mod_cast (by simpa using (sum_multiset_count s).symm :
    ∑ j ∈ s.toFinset, s.count j * j = s.sum)

theorem sum_counts (s : Shape) : ∑ j ∈ s.toFinset, s.count j = s.card := by
  simp

theorem card_le (hs : s ∈ types n) : s.card ≤ n := by
  rw [← sum_counts]
  refine le_trans (b := ∑ j ∈ s.toFinset, s.count j * j)
    (sum_le_sum fun j hj => Nat.le_mul_of_pos_right _ (by have := length_bounds hs hj; omega)) ?_
  have he := sum_multiset_count s
  simpa using he ▸ (mem_types.mp hs).1

theorem fixed_card (σ : Perm (Fin n)) :
    fixed n σ.cycleType = #{i | σ i = i} := by
  rw [fixed, sum_cycleType]
  have h : σ.supportFinset = univ.filter (fun i => σ i ≠ i) := by ext; simp
  have he := card_filter_add_card_filter_not (s := univ) (fun i => σ i = i)
  rw [h]
  simp only [card_univ, Fintype.card_fin] at he
  exact (congrArg (fun t => t - #{i | σ i ≠ i}) he.symm).trans (Nat.add_sub_cancel _ _)

private theorem atom (hs : s ∈ types n) (p a : ℝ) :
    (#{σ : Perm (Fin n) | σ.cycleType = s} : ℝ) * exp (logWeight n p a s) =
      n.factorial * exp (score n p a s) := by
  let D := (fixed n s).factorial * s.prod * ∏ j ∈ s.toFinset, (s.count j).factorial
  have hd : #{σ : Perm (Fin n) | σ.cycleType = s} * D = n.factorial := by
    simpa only [Fintype.card_fin, ite_eq_left (mem_types.mp hs), D, fixed] using
      card_of_cycleType_mul_eq (Fin n) s
  have hp : 0 < (D : ℝ) := by
    have hh : D ≠ 0 := right_ne_zero_of_mul (hd.trans_ne (Nat.factorial_ne_zero n))
    positivity
  have ho (j) (hj : j ∈ s.toFinset) : 0 < (j : ℝ) := by
    exact_mod_cast (show 0 < j by have := length_bounds hs hj; omega)
  have he : logWeight n p a s = log D + score n p a s := by
    unfold D
    rw [prod_multiset_count, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
      log_mul, log_mul, log_prod, log_prod]
    · simp only [Nat.cast_pow, log_pow, logWeight, score, term, mul_sub, sum_sub_distrib]
      ring
    all_goals try simp only [Nat.cast_pow]
    all_goals try positivity
    all_goals try (intro j hj; have := ho j hj; positivity)
    all_goals try apply mul_ne_zero (by positivity)
    all_goals exact prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (ho j hj).ne'
  rw [he, exp_add, exp_log hp, ← mul_assoc, ← Nat.cast_mul, hd]

/-- Group the genuine permutation law by cycle type, also for restricted events. -/
theorem expectation (n : ℕ) (p a : ℝ) (S : Finset Shape) (hS : S ⊆ types n) :
    (∑ σ : Perm (Fin n) with σ.cycleType ∈ S, exp (logWeight n p a σ.cycleType)) /
      (n.factorial : ℝ) = ∑ s ∈ S, exp (score n p a s) := by
  rw [div_eq_iff (by positivity), mul_comm, mul_sum, ← sum_fiberwise_of_maps_to
    (g := fun σ : Perm (Fin n) => σ.cycleType) (t := S) (fun _ h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro s hs
  rw [← atom (hS hs), filter_filter]
  have eq : univ.filter (fun σ : Perm (Fin n) => σ.cycleType ∈ S ∧ σ.cycleType = s) =
      univ.filter (fun σ => σ.cycleType = s) := by ext σ; simp +contextual [and_comm, hs]
  rw [eq]
  exact (sum_congr rfl (fun σ h => congrArg (fun u => exp (logWeight n p a u))
    (mem_filter.mp h).2)).trans (by rw [sum_const, nsmul_eq_mul])

private theorem harmonic (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + log n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; norm_num
    have hp : (0 : ℝ) < n := by positivity
    have h := log_le_sub_one_of_pos (show (0:ℝ) < n / ((n : ℝ) + 1) by positivity)
    rw [log_div hp.ne' (by positivity)] at h
    have he : (n:ℝ) / (n + 1) + ((n:ℝ)+1)⁻¹ = 1 := by field_simp
    rw [sum_range_succ, Nat.cast_succ]
    linarith

/-- The tilt on the nontrivial counts, after dropping the size constraint. -/
def remainder (B : ℝ) (s : Shape) :=
  ∑ j ∈ s.toFinset, term (B - log j) (s.count j)

theorem remainder_bound (n : ℕ) (B : ℝ) :
    ∑ s ∈ types n, exp (remainder B s) ≤ exp (exp B * (1 + log n)) := by
  let R (i : Fin n) (k : ℕ) := (exp B / ((i.val : ℝ) + 1))^k / k.factorial
  let code (s : Shape) (i : Fin n) := s.count (i.val + 1)
  have hm {s : Shape} (hs : s ∈ types n) (j : ℕ) (hj : j ∈ s) :
      1 ≤ j ∧ j ≤ n := by
    have := length_bounds hs (Multiset.mem_toFinset.mpr hj)
    omega
  have inj : Set.InjOn code ↑(types n) := by
    intro s hs t ht h
    ext j
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · simpa [code, Nat.sub_add_cancel hj.1] using congrFun h (⟨j-1,by omega⟩ : Fin n)
    · rw [Multiset.count_eq_zero.mpr (mt (hm hs _) hj),
        Multiset.count_eq_zero.mpr (mt (hm ht _) hj)]
  have bound (s) (hs : s ∈ types n) :
      exp (remainder B s) = ∏ i : Fin n, R i (code s i) := by
    let f (j : ℕ) := term (B - log j) (s.count j)
    have he : remainder B s = ∑ i : Fin n, f (i.val+1) := by
      have hh := Finset.sum_Ico_eq_sum_range f 1 (n+1)
      simp only [Nat.add_sub_cancel, add_comm 1] at hh
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)), ← hh]
      apply sum_subset
      · intro j hj
        have := length_bounds hs hj
        exact mem_Ico.mpr (by omega)
      · intro j _ hj
        simp [term, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)]
    rw [he, Real.exp_sum]
    apply prod_congr rfl
    intro i _
    simp only [f, term, R, code, Real.exp_sub, Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one,
      Real.exp_log (show 0 < (i.val : ℝ) + 1 by positivity), Real.exp_log (by positivity :
        0 < ((s.count (i.val+1)).factorial : ℝ))]
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin n => range (n+1)), ∏ i : Fin n, R i (x i) := by
      refine sum_le_sum_of_injOn code inj ?_ (fun s hs => (bound s hs).le)
        (fun x _ _ => prod_nonneg fun i _ => by unfold R; positivity)
      rw [image_subset_iff]
      intro s hs
      exact Fintype.mem_piFinset.mpr fun i =>
        mem_range.mpr (Nat.lt_succ_iff.mpr ((Multiset.count_le_card _ _).trans (card_le hs)))
    _ ≤ ∏ i : Fin n, exp (exp B / ((i.val : ℝ) + 1)) := by
      rw [← prod_univ_sum (fun _ => range (n+1)) R]
      exact prod_le_prod₀ (fun i _ => sum_nonneg fun k _ => by unfold R; positivity)
        (fun i _ => Real.sum_le_exp_of_nonneg (by positivity) _)
    _ ≤ _ := by
      rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range (fun i => exp B / ((i : ℝ) + 1))]
      simp only [div_eq_mul_inv, ← mul_sum]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harmonic n) (exp_pos _).le)

end IsingGraphCovers.PaperVII.Cycles
