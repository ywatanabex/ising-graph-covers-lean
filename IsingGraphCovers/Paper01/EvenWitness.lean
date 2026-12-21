module
public import IsingGraphCovers.Paper01.LeadingLaw
public import IsingGraphCovers.Paper01.BetheWarm

/-! An even subgraph survives the deletion of a chord when the rank is at least two.
Its copies on arbitrary subsets of sheets give an extensive gain. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

open Finset CycleLift Circuit

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem even_exists (G : Graph V E) (hv : Nonempty V) (S : Finset E)
    (hS : Fintype.card V ≤ S.card) : ∃ A ⊆ S, A.Nonempty ∧ IsEven G A := by
  let W (s : Spin V) := ∏ e ∈ S, (1 + sign (s (G.src e))*sign (s (G.dst e)))
  have nn (s) : 0 ≤ W s := by
    refine prod_nonneg fun e _ => ?_
    cases s (G.src e) <;> cases s (G.dst e) <;> norm_num [sign]
  have low : 2 * (2:ℝ)^S.card ≤ ∑ s, W s := by
    have ne : (fun _ : V => true) ≠ (fun _ => false) := fun h =>
      Bool.noConfusion (congrFun h (Classical.choice hv))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := W)
      (subset_univ {fun _ : V => true,fun _ : V => false}) (fun s _ _ => nn s))
    rw [sum_pair ne]
    simp [W,sign,two_mul,show (1:ℝ)+1 = 2 by norm_num]
  have eq : ∑ s, W s = ∑ A ∈ S.powerset, if IsEven G A then (2:ℝ)^Fintype.card V else 0 := by
    simp only [W,prod_one_add]
    rw [sum_comm]
    exact sum_congr rfl fun A _ => sum_prod_bond G A
  by_contra! bad
  have ub : ∑ s, W s = (2:ℝ)^Fintype.card V := by
    rw [eq,sum_eq_single ∅]
    · simp [IsEven,degree]
    · intro A hA ne
      exact ite_eq_right (bad A (mem_powerset.mp hA) (ne_empty_iff_nonempty.mp ne))
    simp
  rw [ub] at low
  have a : (2:ℝ)^Fintype.card V ≤ 2^S.card :=
    pow_le_pow_right₀ (by norm_num) hS
  linarith [show 0 < (2:ℝ)^S.card by positivity]

omit [DecidableEq V] [DecidableEq E] in
theorem ample (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    Fintype.card V < Fintype.card E := by
  unfold Graph.cycleRank Graph.components at hr
  rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr
  omega

omit [DecidableEq E] in
theorem lifted_even (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (w : Wiring E m) (hm : 0 < m) : ∃ A, A.Nonempty ∧ IsEven (G.lift w) A := by
  have hn : Nonempty (V × Fin m) := ⟨Classical.choice hc.nonempty,⟨0,hm⟩⟩
  obtain ⟨A,_,he⟩ := even_exists (G.lift w) hn univ (by
    rw [card_univ,Fintype.card_prod,Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (ample hc hr).le)
  exact ⟨A,he⟩

omit [Fintype V] [Fintype E] in
theorem copies (w : Wiring E m) {A : Finset E} (ha : IsEven G A)
    (hw : ∀ e ∈ A, w e = 1) (S : Finset (Fin m)) : IsEven (G.lift w) (A ×ˢ S) := by
  rintro ⟨v,i⟩
  have f : ((A ×ˢ S).filter fun x => (G.lift w).src x = (v,i)) =
      (A.filter (fun e => G.src e = v)) ×ˢ (S.filter (· = i)) := by
    ext ⟨e,j⟩
    simp [Graph.lift]; tauto
  have g : ((A ×ˢ S).filter fun x => (G.lift w).dst x = (v,i)) =
      (A.filter (fun e => G.dst e = v)) ×ˢ (S.filter (· = i)) := by
    ext ⟨e,j⟩
    by_cases he : e ∈ A
    · simp [Graph.lift,he,hw e he]; tauto
    simp [he]
  rw [degree,f,g,card_product,card_product,← add_mul]
  exact (ha v).mul_right _

end IsingGraphCovers.Orbits
