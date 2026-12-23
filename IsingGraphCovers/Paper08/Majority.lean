module

public import IsingGraphCovers.Paper08.Repair

/-! Strict-majority correction for a finite group action. -/
@[expose] public section
namespace IsingGraphCovers.Repair
open Finset
variable {X : Type} (K : Type) [Group K] [MulAction K X] [Fintype K]
variable [DecidableEq X] (P : Equiv.Perm X)

def votes (x y : X) := univ.filter fun a : K => P (a • x) = a • y
def Majority (x y : X) : Prop := Fintype.card K < 2 * (votes K P x y).card

omit [Group K] in
private theorem meet {s t : Finset K} (hs : Fintype.card K < 2 * s.card)
    (ht : Fintype.card K < 2 * t.card) : ∃ a, a ∈ s ∧ a ∈ t := by
  classical
  have hc := card_union_add_card_inter s t
  have hu := card_le_univ (s ∪ t)
  have h : 0 < (s ∩ t).card := by omega
  obtain ⟨a,ha⟩ := card_pos.mp h
  exact ⟨a, mem_inter.mp ha⟩

theorem majority_extension [Finite X] :
    ∃ Q : Equiv.Perm X, (∀ (a : K) x, Q (a • x) = a • Q x) ∧
      ∀ x y, Majority K P x y → Q x = y := by
  apply equivariant_extension (R := Majority K P)
  · intro x y z h k
    obtain ⟨a,ha,hb⟩ := meet K h k
    exact smul_left_cancel a ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · intro x y z h k
    obtain ⟨a,ha,hb⟩ := meet K h k
    exact smul_left_cancel a (P.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  · intro a x y h
    have card : (votes K P (a • x) (a • y)).card = (votes K P x y).card := by
      apply card_bij' (fun b _ => b * a) (fun b _ => b * a⁻¹)
      · intro b hb; simpa [votes, mul_smul] using hb
      · intro b hb; simpa [votes, mul_smul] using hb
      · intros; simp
      · intros; simp
    unfold Majority
    rw [card]
    exact h

/-- Lemma 5.6 in integer counts. The left side is |K| times the number
of changes. The starting action of K must already be exact. -/
theorem repair [Fintype X] :
    ∃ Q : Equiv.Perm X, (∀ (a : K) x, Q (a • x) = a • Q x) ∧
      Fintype.card K * (univ.filter fun x => Q x ≠ P x).card ≤
        2 * ∑ a : K, (univ.filter fun x => P (a • x) ≠ a • P x).card := by
  obtain ⟨Q,hq,h⟩ := majority_extension K P
  refine ⟨Q,hq,?_⟩
  have point (x : X) : Fintype.card K * (if Q x ≠ P x then 1 else 0) ≤
      2 * (univ.filter fun a : K => P (a • x) ≠ a • P x).card := by
    split
    · next hne =>
        have hn : ¬ Majority K P x (P x) := fun ht => hne (h _ _ ht)
        unfold Majority votes at hn
        have hc := card_filter_add_card_filter_not (s := univ) (fun a : K => P (a • x) = a • P x)
        rw [card_univ] at hc
        simp only [ne_eq]
        omega
    · simp
  have hs := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [← mul_sum, sum_boole, Nat.cast_id] at hs
  refine hs.trans_eq ?_
  congr 1
  have count {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
  simp only [count]
  rw [sum_comm]

end IsingGraphCovers.Repair
