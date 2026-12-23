module
public import IsingGraphCovers.Paper01.LogWeight
public import IsingGraphCovers.Paper02.FlatPairs
public import Mathlib.GroupTheory.Perm.Centralizer

/-! Theorem A. Exact probabilities of cycle types including fixed points.
The geometric weights give a linear error uniform over all partitions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Real Finset Equiv Perm
open scoped Classical
variable {n : ℕ}

def shape (σ : Perm (Fin n)) : Nat.Partition n :=
  ⟨σ.partition.parts, σ.partition.parts_pos, by rw [Nat.Partition.parts_sum,Fintype.card_fin]⟩

theorem shape_onto (n : ℕ) : Function.Surjective (shape (n := n)) := by
  intro p
  let q : Nat.Partition (Fintype.card (Fin n)) := ⟨p.parts,p.parts_pos,by rw [p.parts_sum,Fintype.card_fin]⟩
  obtain ⟨σ,h⟩ := Surfaces.partition_onto q
  exact ⟨σ,Nat.Partition.ext (by have e := congrArg Nat.Partition.parts h; exact e)⟩

def denom (s : Multiset ℕ) := s.prod * ∏ j ∈ s.toFinset, (s.count j).factorial

private theorem add_ones (s : Multiset ℕ) (h : 1 ∉ s) (k : ℕ) :
    denom (s + Multiset.replicate k 1) = k.factorial * denom s := by
  have sub : (s + Multiset.replicate k 1).toFinset ⊆ insert 1 s.toFinset := by
    intro a ha
    simp only [Multiset.mem_toFinset,Multiset.mem_add,Multiset.mem_replicate] at ha
    rcases ha with ha|⟨_,rfl⟩
    · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr ha)
    · simp
  unfold denom
  rw [prod_subset sub (fun j _ hj => by simp [Multiset.count_eq_zero.mpr
    (mt Multiset.mem_toFinset.mpr hj)]),prod_insert (by simpa using h)]
  have eq : ∀ j ∈ s.toFinset, (s + Multiset.replicate k 1).count j = s.count j := by
    intro j hj
    have ne : j ≠ 1 := by rintro rfl; exact h (Multiset.mem_toFinset.mp hj)
    simp [Multiset.count_replicate, Ne.symm ne]
  rw [prod_congr rfl (fun j hj => congrArg Nat.factorial (eq j hj))]
  simp [Multiset.count_eq_zero.mpr h]
  ring

theorem exact_count (p : Nat.Partition n) :
    #{σ : Perm (Fin n) | shape σ = p} * denom p.parts = n.factorial := by
  obtain ⟨τ,rfl⟩ := shape_onto n p
  have eq (σ : Perm (Fin n)) : shape σ = shape τ ↔ σ.cycleType = τ.cycleType := by
    rw [← isConj_iff_cycleType_eq, partition_eq_of_isConj]
    exact ⟨fun h => Nat.Partition.ext (by have e := congrArg Nat.Partition.parts h; exact e),
      fun h => Nat.Partition.ext (by have e := congrArg Nat.Partition.parts h; exact e)⟩
  have ok := (exists_with_cycleType_iff (Fin n) (m := τ.cycleType)).mp ⟨τ,rfl⟩
  simp_rw [eq]
  change _ * denom τ.partition.parts = _
  rw [parts_partition,add_ones _ (fun h => by have := ok.2 _ h; omega), ← sum_cycleType]
  unfold denom
  rw [← mul_assoc (Fintype.card (Fin n) - τ.cycleType.sum).factorial,
    card_of_cycleType_mul_eq,ite_eq_left ok,Fintype.card_fin]

theorem mass (p : Nat.Partition n) :
    ∑ j ∈ p.parts.toFinset, p.parts.count j * j = n := by
  simpa using ((Finset.sum_multiset_count p.parts).symm.trans p.parts_sum)

theorem num_types (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2^n := by
  exact (Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := n))).trans
    (by rw [composition_card]; exact Nat.pow_le_pow_right (by decide) (by omega))

private theorem one_length (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
    (h : m*j ≤ n) :
    let w := (m:ℝ)*log j + log (m.factorial:ℝ)
    w ≤ m*log n ∧ m*log n - w ≤ 2*((m:ℝ)*j) + n*(1/2:ℝ)^j := by
  have pj : 0 < (j:ℝ) := by positivity
  have pm : 0 < (m:ℝ) := by positivity
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h
  have f := Residual.factorial_gap m
  dsimp only
  constructor
  · have b := log_le_log (mul_pos pm pj) (show (m:ℝ)*j ≤ n by exact_mod_cast h)
    rw [log_mul pm.ne' pj.ne'] at b
    nlinarith [mul_le_mul_of_nonneg_left b pm.le]
  have b := log_le_sub_one_of_pos (show 0 < (n:ℝ)*(1/2:ℝ)^j/m by positivity)
  rw [log_div (by positivity) pm.ne', log_mul (by positivity) (by positivity),log_pow,
    log_div (by norm_num) (by norm_num),log_one,le_sub_iff_add_le,le_div_iff₀ pm] at b
  have g : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have u : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  linarith [mul_nonneg pm.le (log_nonneg u),mul_le_mul_of_nonneg_left g (mul_pos pm pj).le,
    mul_le_mul_of_nonneg_left u pm.le,f.1]

theorem uniform_error (p : Nat.Partition n) :
    let a := (p.parts.card:ℝ)*log n
    log (denom p.parts : ℝ) ≤ a ∧ a - log (denom p.parts : ℝ) ≤ 4*n := by
  let s := p.parts.toFinset
  let m := p.parts.count
  have pos (j) (hj : j ∈ s) := p.parts_pos (Multiset.mem_toFinset.mp hj)
  have f (j) (hj : j ∈ s) := one_length j (m j) (pos j hj)
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj))
    ((single_le_sum (f := fun i => m i * i) (by intros; omega) hj).trans_eq (mass p))
  have eq : log (denom p.parts : ℝ) =
      ∑ j ∈ s, ((m j:ℝ)*log j + log ((m j).factorial:ℝ)) := by
    unfold denom
    rw [prod_multiset_count, ← prod_mul_distrib,Nat.cast_prod,log_prod]
    · apply sum_congr rfl
      intro j hj
      have := pos _ hj
      rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
    · intro j hj
      have := pos _ hj
      positivity
  have cnt : (p.parts.card:ℝ)*log n = ∑ j ∈ s, (m j:ℝ)*log n := by
    rw [← sum_mul,← Nat.cast_sum,Multiset.toFinset_sum_count_eq]
  dsimp only
  rw [eq,cnt]
  refine ⟨sum_le_sum (fun j hj => (f j hj).1),?_⟩
  rw [← sum_sub_distrib]
  apply (sum_le_sum (fun j hj => (f j hj).2)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have a : ∑ j ∈ s, (m j:ℝ)*j = n := by exact_mod_cast mass p
  have b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum s (by intros; positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at b
  rw [a]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]

end IsingGraphCovers.Cycles
