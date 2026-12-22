module
public import IsingGraphCovers.Paper02.TreeExtension
public import IsingGraphCovers.Paper02.Overlap
import all IsingGraphCovers.Paper01.LiftProjection

/-! Four even sets in a coset of the span of two shortest circuits.
Each edge of their union occurs twice. If the circuits overlap, there is
not enough length for all four sets to be nonempty. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Finset CycleLift Orbits Faces Residual
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {A B : Finset E} {g : ℕ}

private def flip (C D : Finset E) := (C ∪ D) \ (C ∩ D)

omit [DecidableEq V] in
private theorem four_lengths {C : Finset E} (sub : C ⊆ A ∪ B) :
    C.card + (flip C A).card + (flip C B).card + (flip (flip C A) B).card =
      2*(A ∪ B).card := by
  have total (D : Finset E) (hd : D ⊆ A ∪ B) :
      D.card = ∑ e ∈ A ∪ B, if e ∈ D then 1 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hd,sum_const]
    simp
  rw [total C sub,total (flip C A) (by intro e he; simp [flip] at he; grind),
    total (flip C B) (by intro e he; simp [flip] at he; grind),
    total (flip (flip C A) B) (by intro e he; simp [flip] at he; grind),
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_comm,← smul_eq_mul,
    ← sum_const]
  apply sum_congr rfl
  intro e he
  simp only [flip,mem_sdiff,mem_union,mem_inter] at *
  by_cases a : e ∈ A <;> by_cases b : e ∈ B <;> by_cases c : e ∈ C <;> simp_all

theorem pair_forest (hg : ForestBelow G g)
    (ha : IsCircuit G A) (hb : IsCircuit G B) (ea : A.card = g) (eb : B.card = g)
    (hi : (A ∩ B).Nonempty) {a b : E} (aa : a ∈ A) (ab : a ∉ B) (bb : b ∈ B) :
    IndependentEdges G (((A ∪ B).erase a).erase b) := by
  intro C sub ne ev
  have ac : a ∉ C := fun h => notMem_erase _ _ ((erase_subset ..) (sub h))
  have bc : b ∉ C := fun h => notMem_erase _ _ (sub h)
  have sub' := sub.trans ((erase_subset ..).trans (erase_subset ..))
  have eq := four_lengths sub'
  have x : a ∈ flip C A := by simp [flip,aa,ac]
  have y : b ∈ flip C B := by simp [flip,bb,bc]
  have z : a ∈ flip (flip C A) B := by simp [flip,ab,ac,aa]
  have h1 := base_girth hg C ne ev
  have h2 := base_girth hg _ ⟨a,x⟩ (strip ev ha.2.1)
  have h3 := base_girth hg _ ⟨b,y⟩ (strip ev hb.2.1)
  have h4 := base_girth hg _ ⟨a,z⟩ (strip (strip ev ha.2.1) hb.2.1)
  have h5 := card_union_add_card_inter A B
  have h6 := card_pos.mpr hi
  omega

variable [Fintype V] [Fintype E]
theorem pair_tree (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hg : ForestBelow G g)
    (ha : IsCircuit G A) (hb : IsCircuit G B) (ea : A.card = g) (eb : B.card = g)
    (hne : A ≠ B) (hi : (A ∩ B).Nonempty) :
    ∃ (U : RootedTree G) (K : Finset (Chord U)), K.card ≤ 2 ∧
      ∀ d : Chord U, d.val ∈ A ∪ B → d ∈ K := by
  obtain ⟨a,aa,ab⟩ := Finset.not_subset.mp (show ¬ A ⊆ B from
    fun h => hne (eq_of_subset_of_card_le h (eb.trans ea.symm).le))
  obtain ⟨b,bb⟩ := hb.1
  obtain ⟨U,hU⟩ := extend_to_tree hc hr (pair_forest hg ha hb ea eb hi aa ab bb)
  let K := univ.filter fun d : Chord U => d.val ∈ ({a,b} : Finset E)
  refine ⟨U,K,?_,?_⟩
  · have sub : K.image Subtype.val ⊆ ({a,b} : Finset E) := by
      rintro d hd
      obtain ⟨d,hd',rfl⟩ := mem_image.mp hd
      exact (mem_filter.mp hd').2
    rw [← card_image_of_injective K Subtype.val_injective]
    exact (card_le_card sub).trans (card_le_two)
  intro d hd
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  by_contra n
  simp at n
  exact d.property (hU _ (mem_erase.mpr ⟨n.2,mem_erase.mpr ⟨n.1,hd⟩⟩))

theorem shared_early (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hg : ForestBelow G g) (ha : A ∈ shortest G g) (hb : B ∈ shortest G g)
    (hne : A ≠ B) (hi : (A ∩ B).Nonempty) {J : ℝ} (h : Small E g J) :
    let b := pairGain g (A ∩ B).card J
    tau G (fun _ => J) 0 (P G J) ≤ 2/b ∧ 2/b < 1/cycleGain g J ∧
      (2 < G.cycleRank → sigma G (fun _ => J) 0 (P G J) ≤ 2/b) := by
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  have a := (mem_filter.mp ha).2
  have b := (mem_filter.mp hb).2
  obtain ⟨U,K,hk,hs⟩ := pair_tree hc hr hg a b ea eb hne hi
  exact overlap_thresholds hc hr U h a b ea eb hne hi K hk hs

end IsingGraphCovers.Circuit
