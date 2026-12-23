module
public import IsingGraphCovers.Paper03.Types

/-! The compact space of cycle densities y_j = x_j/j. Lost sheet mass
is assigned to infinity. Rounding uses every size, with one residual cycle. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Real Finset Filter Topology
variable {n : ℕ} {y : ℕ → ℝ}

def space : Set (ℕ → ℝ) :=
  {y | 0 ≤ y ∧ y 0 = 0 ∧ ∀ s : Finset ℕ, ∑ j ∈ s, y j * j ≤ 1}

def profile (p : Nat.Partition n) (j : ℕ) := (p.parts.count j : ℝ) / n

theorem compact : IsCompact space := by
  have eq : space = Set.Ici 0 ∩ {y : ℕ → ℝ | y 0 = 0} ∩
      ⋂ s : Finset ℕ, {y : ℕ → ℝ | ∑ j ∈ s, y j * j ≤ 1} := by
    ext; simp [space,and_assoc]
  apply (isCompact_Icc (a := (0 : ℕ → ℝ)) (b := fun _ => 1)).of_isClosed_subset
  · rw [eq]
    exact (isClosed_Ici.inter (isClosed_eq (continuous_apply 0) continuous_const)).inter
      (isClosed_iInter (fun s => isClosed_le (by fun_prop) continuous_const))
  intro x hx
  refine ⟨hx.1,fun j => ?_⟩
  have h := hx.2.2 {j}
  simp only [sum_singleton] at h
  by_cases e : j = 0
  · simp [e,hx.2.1]
  exact (le_mul_of_one_le_right (hx.1 j) (show (1:ℝ) ≤ j by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e)).trans h

theorem profile_mem (p : Nat.Partition n) : profile p ∈ space := by
  have hz : 0 ∉ p.parts := fun h => lt_irrefl _ (p.parts_pos h)
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    by simp [profile,Multiset.count_eq_zero.mpr hz],fun s => ?_⟩
  have h : ∑ j ∈ s, p.parts.count j * j ≤ n := by
    apply le_trans _ (mass p).le
    rw [← sum_filter_ne_zero]
    apply sum_le_sum_of_subset (fun j hj => Multiset.mem_toFinset.mpr ?_)
    exact Multiset.count_pos.mp (Nat.pos_of_ne_zero (left_ne_zero_of_mul (mem_filter.mp hj).2))
  simp only [profile,div_mul_eq_mul_div,← sum_div]
  by_cases e : n = 0
  · simp [e]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

def cost (y : ℕ → ℝ) := ∑' j, y j

theorem cost_profile (p : Nat.Partition n) : cost (profile p) = p.parts.card / (n:ℝ) := by
  unfold cost
  rw [tsum_eq_sum (s := p.parts.toFinset) (fun j hj => by
    simp [profile,Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hj)])]
  simp only [profile,← sum_div,← Nat.cast_sum,Multiset.toFinset_sum_count_eq]

def rounded (y : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, Multiset.replicate ⌊(n:ℝ)*y j⌋₊ j

theorem fits (hy : y ∈ space) (n : ℕ) : (rounded y n).sum ≤ n := by
  unfold rounded
  rw [Multiset.sum_sum]
  simp only [Multiset.sum_replicate,smul_eq_mul]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ ∑ j ∈ range n, (n:ℝ)*y j*j := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hy.1 j)))
        (Nat.cast_nonneg _)
    _ ≤ n := by
      simp_rw [mul_assoc,← mul_sum]
      exact mul_le_of_le_one_right (by positivity) (hy.2.2 _)

def realize (hy : y ∈ space) (n : ℕ) : Nat.Partition n :=
  Nat.Partition.ofSums n (rounded y n + {n - (rounded y n).sum}) (by simp [Nat.add_sub_of_le (fits hy n)])

theorem recovery (hy : y ∈ space) :
    Tendsto (fun n => profile (realize hy n)) atTop (𝓝 y) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases hj : j = 0
  · simp only [hj,(profile_mem _).2.1,hy.2.1]
    exact tendsto_const_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop j] with n hn
  have a : (rounded y n).count j = ⌊(n:ℝ)*y j⌋₊ := by
    simp [rounded,Multiset.count_sum',Multiset.count_replicate,hn]
  have b : Multiset.count j ({n - (rounded y n).sum} : Multiset ℕ) ≤ 1 := by
    simp [Multiset.count_singleton]; split <;> omega
  have lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hy.1 j))
  have up := Nat.lt_floor_add_one ((n:ℝ)*y j)
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  rw [Real.dist_eq,profile,realize,Nat.Partition.count_ofSums_of_ne_zero _ hj,
    Multiset.count_add,a,Nat.cast_add,abs_le]
  have b' := Nat.cast_le (α := ℝ) |>.mpr b
  push_cast at b'
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (Multiset.count j
    ({n - (rounded y n).sum} : Multiset ℕ))]

end IsingGraphCovers.Cycles
