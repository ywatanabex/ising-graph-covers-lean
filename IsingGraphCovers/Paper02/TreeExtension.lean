module
public import IsingGraphCovers.Paper02.FrameBound
import all IsingGraphCovers.Paper01.Transitivity

/-! A forest extends to a rooted tree. The proof uses the parity of a
cut in an even subgraph, so it also works for parallel edges. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open CycleLift Finset Orbits Faces Residual
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}

def IndependentEdges (G : Graph V E) (S : Finset E) : Prop :=
  ∀ A ⊆ S, A.Nonempty → ¬ IsEven G A

variable [Fintype V] [Fintype E]

omit [Fintype E] [DecidableEq E] in
theorem even_cut {A : Finset E} (he : IsEven G A) (P : V → Prop)
    {e : E} (ha : e ∈ A) (h : ∀ d ∈ A, d ≠ e → (P (G.dst d) ↔ P (G.src d))) :
    P (G.dst e) ↔ P (G.src e) := by
  let s : Spin V := fun v => decide (P v)
  have eq := prod_bond G A s
  have ev (v : V) : sign (s v) ^ degree G A v = 1 := by
    cases h : s v <;> simp [sign,(he v).neg_one_pow]
  simp only [ev,prod_const_one] at eq
  rw [prod_eq_single_of_mem e ha] at eq
  · by_cases x : P (G.dst e) <;> by_cases y : P (G.src e) <;>
      simp_all only [s,sign,decide_eq_true_eq,ite_true,ite_false] <;> norm_num at *
  intro d hd ne
  by_cases x : P (G.src d) <;> simp [s,sign,h d hd ne,x]

theorem extend_to_tree (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {S : Finset E} (hn : IndependentEdges G S) :
    ∃ T : RootedTree G, ∀ e ∈ S, T.IsTreeEdge e := by
  let U := univ.filter (fun R => S ⊆ R ∧ IndependentEdges G R)
  obtain ⟨R,hR,max⟩ := exists_max_image U Finset.card
    ⟨S,mem_filter.mpr ⟨mem_univ _,Finset.Subset.refl _,hn⟩⟩
  obtain ⟨ss,ind⟩ := (mem_filter.mp hR).2
  let H : Graph V ↥R := ⟨fun i => G.src i.val,fun i => G.dst i.val,fun i => G.loopless i.val⟩
  have con : H.support.Connected := by
    refine (Orbits.test H).mpr ⟨hc.nonempty,fun P h => ((Orbits.test _).mp hc).2 P ?_⟩
    intro e
    by_cases he : e ∈ R
    · exact h ⟨e,he⟩
    have notind : ¬ IndependentEdges G (insert e R) := by
      intro b
      have := max (insert e R) (mem_filter.mpr ⟨mem_univ _,ss.trans (subset_insert ..),b⟩)
      rw [card_insert_of_notMem he] at this
      omega
    unfold IndependentEdges at notind
    push Not at notind
    obtain ⟨A,hA,hne,even⟩ := notind
    have ha : e ∈ A := by
      by_contra no
      exact ind A (fun d hd => (mem_insert.mp (hA hd)).resolve_left
        (fun heq => no (heq ▸ hd))) hne even
    exact even_cut even P ha (fun d hd ne => h ⟨d,(mem_insert.mp (hA hd)).resolve_left ne⟩)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (ample hc hr))
  let _inst := TreeGauge.nonempty_edge H con (G.loopless a)
  let T := TreeGauge.bfsTree H con (Classical.choice hc.nonempty)
  have lt : R.card < Fintype.card V := by
    by_contra! bad
    obtain ⟨A,hA,ne,ev⟩ := even_exists G hc.nonempty R bad
    exact ind A hA ne ev
  have onto : Function.Surjective (fun i : {e // T.IsTreeEdge e} => i.val) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr _ |>.2
    refine ⟨Subtype.val_injective,?_⟩
    have a := T.card_treeEdges
    rw [Nat.card_eq_fintype_card] at a
    have b := Fintype.card_le_of_injective _ (Subtype.val_injective (p := T.IsTreeEdge))
    rw [Fintype.card_coe] at b ⊢
    exact le_antisymm b (by rw [a]; omega)
  let T' : RootedTree G := ⟨T.root,T.depth,fun v => (T.edge v).val,T.depth_eq_zero,T.parent_edge⟩
  refine ⟨T',?_⟩
  intro e he
  obtain ⟨⟨a,⟨v,hv,h⟩⟩,eq⟩ := onto ⟨e,ss he⟩
  exact ⟨v,hv,congrArg Subtype.val (h.trans eq)⟩

end IsingGraphCovers.Circuit
