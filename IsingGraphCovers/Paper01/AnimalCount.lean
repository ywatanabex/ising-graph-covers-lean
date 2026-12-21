module
public import IsingGraphCovers.Paper01.CircuitTail

/-! Counting connected sets by adaptive membership queries. At most D k
queries are needed on the closed neighbourhood of k accepted elements. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Polymer
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {α : Type} [DecidableEq α] (R : α → Finset α)

def Joined (C : Finset α) : Prop :=
  C.Nonempty ∧ ∀ S ⊆ C, S.Nonempty → S ≠ C → ∃ e ∈ S, ∃ f ∈ C, f ∉ S ∧ f ∈ R e

private theorem queries {D k : ℕ} (deg : ∀ a, (R a).card ≤ D) (n : ℕ)
    (S Q : Finset α) (A : Finset (Finset α))
    (ne : S.Nonempty) (sub : S ⊆ Q) (front : Q ⊆ S.biUnion R)
    (h : ∀ C ∈ A, Joined R C ∧ C.card = k ∧ S ⊆ C ∧ ∀ x ∈ Q, x ∈ C → x ∈ S)
    (fuel : D*k ≤ Q.card+n) : A.card ≤ 2^n := by
  induction n using Nat.strong_induction_on generalizing S Q A with
  | ind n IH =>
    by_cases stop : ∀ C ∈ A, S = C
    · have one : A.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
        (stop _ ha).symm.trans (stop _ hb))
      exact one.trans (by exact Nat.one_le_two_pow)
    push Not at stop
    obtain ⟨C,hC,diff⟩ := stop
    obtain ⟨jc,eq,sc,hq⟩ := h C hC
    obtain ⟨e,he,f,hf,fs,fr⟩ := jc.2 S sc ne diff
    have fq : f ∉ Q := fun h' => fs (hq f h' hf)
    have hf' : insert f Q ⊆ S.biUnion R :=
      Finset.insert_subset (mem_biUnion.mpr ⟨e,he,fr⟩) front
    cases n with
    | zero =>
      have hsize : (insert f Q).card ≤ D*k := by
        apply (Finset.card_le_card hf').trans
        apply card_biUnion_le.trans
        apply (sum_le_sum (s := S) (fun a _ => deg a)).trans
        rw [sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left D ((Finset.card_le_card sc).trans_eq eq)
      rw [card_insert_of_notMem fq] at hsize
      omega
    | succ n =>
      have ih := IH n (by omega)
      have fuel' : D*k ≤ (insert f Q).card + n := by rw [card_insert_of_notMem fq]; omega
      rw [← card_filter_add_card_filter_not (s := A) (fun B => f ∈ B),pow_succ,mul_two]
      refine Nat.add_le_add (ih (insert f S) (insert f Q) _ (insert_nonempty ..)
        (Finset.insert_subset_insert f sub) ?_ ?_ fuel') (ih S (insert f Q) _ ne
        (sub.trans (Finset.subset_insert ..)) hf' ?_ fuel')
      · rw [Finset.biUnion_insert]
        exact hf'.trans Finset.subset_union_right
      · intro B hB
        obtain ⟨a,b⟩ := mem_filter.mp hB
        obtain ⟨j,k,s,r⟩ := h B a
        refine ⟨j,k,Finset.insert_subset b s,fun x hx hxb => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|hx'
        · exact mem_insert_self ..
        exact mem_insert_of_mem (r x hx' hxb)
      intro B hB
      obtain ⟨a,b⟩ := mem_filter.mp hB
      obtain ⟨j,k,s,r⟩ := h B a
      refine ⟨j,k,s,fun x hx hxb => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|hx'
      · exact (b hxb).elim
      exact r _ hx' hxb

theorem count {D k : ℕ} (deg : ∀ a, (R a).card ≤ D)
    (a : α) (ha : a ∈ R a) (A : Finset (Finset α))
    (h : ∀ C ∈ A, Joined R C ∧ C.card = k ∧ a ∈ C) : A.card ≤ (2^D)^k := by
  rw [← pow_mul]
  refine queries R (k := k) deg _ {a} {a} A (singleton_nonempty _) (Finset.Subset.refl _)
    (by simpa using ha) ?_ (by omega)
  intro C hc
  obtain ⟨j,s,p⟩ := h C hc
  exact ⟨j,s,singleton_subset_iff.mpr p,fun _ h _ => h⟩

end IsingGraphCovers.Polymer
