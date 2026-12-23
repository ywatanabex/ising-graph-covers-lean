module
public import IsingGraphCovers.Paper04.Slow

/-! A permutation-invariant cut for independent replicas. We use the parity
of the number above the threshold. One nearly fair factor suffices. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Replicas
open Real Chain Finset
variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
    {p : I → α → ℝ} {u : α → ℝ} {y d : ℝ}

def law (p : I → α → ℝ) (w : I → α) : ℝ := ∏ i, p i (w i)

omit [DecidableEq I] [Fintype α] [DecidableEq α] in
theorem positive (hp : ∀ i a, 0 ≤ p i a) (w) : 0 ≤ law p w :=
  prod_nonneg fun i _ => hp i _

omit [DecidableEq α] in
theorem total (one : ∀ i, ∑ a, p i a = 1) : ∑ w, law p w = 1 := by
  simp only [law,← Fintype.prod_sum p,one,prod_const_one]

theorem marginal (one : ∀ i, ∑ a, p i a = 1) (j : I) (B : Finset α) :
    ∑ w ∈ univ.filter (fun w : I → α => w j ∈ B), law p w = ∑ a ∈ B, p j a := by
  let f := fun (i : I) (a : α) => p i a * (if j = i then if a ∈ B then 1 else 0 else 1)
  have h (i : I) : ∑ a, f i a = if j = i then ∑ a ∈ B, p i a else 1 := by
    by_cases e : j = i
    · simp [f,e,mul_ite]
    simp [f,e,one]
  have t := Fintype.prod_sum f
  simp_rw [h] at t
  rw [Fintype.prod_ite_eq j (fun i => ∑ a ∈ B, p i a)] at t
  rw [t,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  unfold f law
  rw [prod_mul_distrib,Fintype.prod_ite_eq j (fun i => if w i ∈ B then 1 else (0:ℝ))]
  simp only [mul_ite,mul_one,mul_zero]

def touched (I : Type) [Fintype I] [DecidableEq I] (B : Finset α) :=
  univ.filter (fun w : I → α => ∃ i, w i ∈ B)

theorem union_bound (hp : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1)
    {B : Finset α} {b : ℝ} (h : ∀ i, ∑ a ∈ B, p i a ≤ b) :
    ∑ w ∈ touched I B, law p w ≤ Fintype.card I * b := by
  calc
    _ ≤ ∑ w, ∑ i, if w i ∈ B then law p w else 0 := by
      rw [touched,sum_filter]
      apply sum_le_sum
      intro w _
      have nn (i : I) (_ : i ∈ univ) : 0 ≤ if w i ∈ B then law p w else 0 :=
        ite_nonneg (positive hp w) le_rfl
      split
      next he =>
        obtain ⟨i,hi⟩ := he
        simpa only [ite_eq_left hi] using single_le_sum nn (mem_univ i)
      exact sum_nonneg nn
    _ ≤ _ := by
      rw [sum_comm]
      simpa using (sum_le_sum (s := univ) (f := fun i =>
        ∑ w, if w i ∈ B then law p w else 0) (g := fun _ => b)
          (fun i _ => by rw [← sum_filter,marginal one]; exact h i))

def bit (u : α → ℝ) (y : ℝ) (a : α) : ℝ := if y < u a then 1 else -1

def parity (u : α → ℝ) (y : ℝ) (w : I → α) := ∏ i, bit u y (w i)

theorem invariant {w v : I → α} (e : Equiv.Perm I)
    (step : ∀ i, |u (w i) - u (v (e i))| ≤ d)
    (outside : w ∉ touched I (univ.filter fun a => |u a-y| ≤ d)) :
    parity u y w = parity u y v := by
  simp only [touched,mem_filter,mem_univ,true_and,not_exists,not_le,lt_abs] at outside
  refine Eq.trans ?_ (Equiv.prod_comp e (fun i => bit u y (v i)))
  refine prod_congr rfl fun i _ => ?_
  have h := abs_le.mp (step i)
  unfold bit
  split_ifs <;> first | rfl | rcases outside i with l|l <;> linarith

omit [DecidableEq α] in
theorem signed_mean {ν : α → ℝ} (one : ∑ a, ν a = 1) (f : α → ℝ) (hf : ∀ a, |f a| = 1) :
    ∑ a, ν a * f a = 2 * ∑ a ∈ above f 0, ν a - 1 := by
  have e (a : α) : ν a * f a = 2*(if 0 < f a then ν a else 0)-ν a := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hf a) with h|h <;> rw [h] <;> norm_num
    ring
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,one,above,sum_filter]

theorem balanced (hp : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1) (j : I)
    (half : (∑ a ∈ above u y, p j a) ∈ Set.Icc (1/4:ℝ) (3/4)) :
    1/4 ≤ ∑ w ∈ above (parity u y) 0, law p w ∧
    1/4 ≤ ∑ w ∈ (above (parity u y) 0)ᶜ, law p w := by
  let r := fun i => ∑ a, p i a * bit u y a
  have ha (a) : |bit u y a| = 1 := by simp [bit]; split <;> norm_num
  have hb (i) : |r i| ≤ 1 := by
    apply (abs_sum_le_sum_abs ..).trans
    simp [abs_mul,ha,abs_of_nonneg (hp i _),one]
  have eq : above (bit u y) 0 = above u y := by
    apply Finset.ext
    intro a
    rw [above,above,mem_filter,mem_filter,bit]
    by_cases h : y < u a <;> norm_num [h]
  have hj : |r j| ≤ 1/2 := by
    unfold r
    rw [signed_mean (one j) _ ha,eq]
    exact abs_le.mpr ⟨by linarith [half.1],by linarith [half.2]⟩
  have bd : |∏ i, r i| ≤ 1/2 := by
    rw [abs_prod,← mul_prod_erase _ _ (mem_univ j)]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans hj
    simpa using prod_le_prod₀ (g := fun _ => (1:ℝ)) (s := univ.erase j) (fun i _ => abs_nonneg (r i)) (fun i _ => hb i)
  have eq' : ∏ i, r i = ∑ w, law p w * parity u y w := by
    simp only [r,Fintype.prod_sum (fun i a => p i a * bit u y a),prod_mul_distrib,parity,law]
  have hh (w : I → α) : |parity u y w| = 1 := by simp [parity,abs_prod,ha]
  rw [eq',signed_mean (total one) _ hh] at bd
  have ht := (sum_add_sum_compl (above (parity u y) 0) (law p)).trans (total one)
  exact ⟨by linarith [(abs_le.mp bd).1],by linarith [(abs_le.mp bd).2]⟩

end IsingGraphCovers.Replicas
