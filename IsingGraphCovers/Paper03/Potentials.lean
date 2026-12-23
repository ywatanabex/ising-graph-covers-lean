module
public import IsingGraphCovers.Paper03.Splice
public import IsingGraphCovers.Paper03.Pressure

/-! Joint large deviations of the logarithmic potentials, with no
convergence assumption and no restriction on the signs of the couplings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Real Equiv Perm Finset Filter Topology Faces Residual
open scoped Classical

private theorem repeat_error (u : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → |u (m+n) - (u m + u n)| ≤ C)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    |u (m*n) - n*u m| ≤ n*C := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · simpa [e]
    have a := abs_le.mp (ih (by omega))
    have b := abs_le.mp (h (m*n) m (by positivity) hm)
    rw [Nat.mul_succ,Nat.cast_succ,abs_le]
    constructor <;> linarith

theorem density_limit (u : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → |u (m+n) - (u m + u n)| ≤ C) :
    ∃ b, Tendsto (fun m => u m / m) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C/ε)
  refine ⟨k,fun m hm n hn => ?_⟩
  have ea : 2*C < ε*m := by
    rw [mul_comm ε,← div_lt_iff₀ he]
    exact hk.trans_le (Nat.cast_le.mpr hm)
  have eb : 2*C < ε*n := by
    rw [mul_comm ε,← div_lt_iff₀ he]
    exact hk.trans_le (Nat.cast_le.mpr hn)
  have pm : 0 < (m:ℝ) := pos_of_mul_pos_right (by linarith : 0 < ε*m) he.le
  have pn : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < ε*n) he.le
  have a := abs_le.mp (repeat_error u C hc h (Nat.cast_pos.mp pm) (Nat.cast_pos.mp pn))
  have b := abs_le.mp (repeat_error u C hc h (Nat.cast_pos.mp pn) (Nat.cast_pos.mp pm))
  rw [Nat.mul_comm n m] at b
  rw [Real.dist_eq,abs_lt]
  constructor <;> field_simp <;>
    linarith [mul_lt_mul_of_pos_right ea pn,mul_lt_mul_of_pos_right eb pm]

def potential (h : ℝ) (z : ℂ) := log ‖(↑(exp (2*h)) : ℂ) - z‖

variable {V E : Type} {G : Graph V E} (T : RootedTree G)
    [Fintype V] [Fintype E] [DecidableEq V] (J : E → ℝ)

theorem cycle_poly {j : ℕ} (hj : 0 < j) :
    poly T J (finRotate j) = poly T J (singleCycle j) := by
  have p : (finRotate j).partition.parts = {j} := by
    rcases j with _|_|j
    · omega
    · exact Nat.Partition.partition_one_parts (shape (finRotate 1))
    rw [parts_partition,cycleType_finRotate,supportFinset_finRotate]
    simp
  rw [factor, pieces,← prod_multiset_map_count]
  change (((finRotate j).partition.parts).map _).prod = _
  rw [p]
  simp

theorem log_coordinate (h : ℝ) {n : ℕ} (hn : 0 < n) :
    tests T J potential n h =
    (energy T J h n / n + Fintype.card V*h - ∑ e, J e) / Fintype.card V := by
  let w := liftTuple T (fun _ => finRotate n)
  have eq := (G.lift w).log_Z_zeros (fun e => J e.1) h
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type] at eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at eq
  rw [tests,← cycle_poly T J hn,rootsTest]
  change (((G.lift w).fieldZeros _).map _).sum / _ =
    (log ((G.lift w).Z (fun e => J e.1) (fun _ => h)) / n + _ - _) / _
  rw [eq,Nat.cast_mul]
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  unfold potential
  field_simp
  ring

variable [DecidableEq E]

theorem potential_limit (hc : G.support.Connected) (hr : G.cycleRank = 1) :
    ∃ b, Tendsto (tests T J potential) atTop (𝓝 b) := by
  have lim (h : ℝ) : ∃ a, Tendsto (fun m => energy T J h m/m) atTop (𝓝 a) := by
    obtain ⟨C,hC,h'⟩ := almost_additive T hc hr J h
    exact density_limit _ C hC h'
  choose a ha using lim
  refine ⟨fun h => (a h + Fintype.card V*h - ∑ e, J e) / Fintype.card V,
    tendsto_pi_nhds.mpr fun h => ?_⟩
  apply ((((ha h).add_const _).sub_const _).div_const _).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (log_coordinate T J h hn).symm

theorem potential_ldp (hc : G.support.Connected) (hr : G.cycleRank = 1) :
    ∃ b, LDP (mixture (tests T J potential) b) ∧
    ∀ (n : ℕ), 0 < n → ∀ U : Set (ℝ → ℝ),
      mean univ (fun w : Wiring E n => if (fun i => fieldTest G J w (potential i)) ∈ U
        then 1 else 0) = prob n (mixture (tests T J potential) b) U := by
  obtain ⟨b,hb⟩ := potential_limit T J hc hr
  exact ⟨b,theoremA T J hc hr potential hb⟩

end IsingGraphCovers.Cycles
