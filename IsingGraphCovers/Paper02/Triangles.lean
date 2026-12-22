module
public import IsingGraphCovers.Paper02.FrameBound

/-! The two bases of Theorem A with one spoke per noncentral vertex. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Triangles
open Circuit CycleLift Real Finset Faces

def diamond : Graph (Fin 4) (Fin 5) where
  src := ![0,0,0,1,1]
  dst := ![1,2,3,2,3]
  loopless := by decide

def bowtie : Graph (Fin 5) (Fin 6) where
  src := ![0,0,0,0,1,3]
  dst := ![1,2,3,4,2,4]
  loopless := by decide

def dTree : RootedTree diamond where
  root := 0
  depth := ![0,1,1,1]
  edge := ![0,0,1,2]
  depth_eq_zero := by decide
  parent_edge := by decide

def bTree : RootedTree bowtie where
  root := 0
  depth := ![0,1,1,1,1]
  edge := ![0,0,1,2,3]
  depth_eq_zero := by decide
  parent_edge := by decide

variable {V E : Type} [DecidableEq V] {G : Graph V E}
theorem star_connected (T : RootedTree G) (hs : ∀ v, v ≠ T.root →
    G.src (T.edge v) = T.root ∧ G.dst (T.edge v) = v) :
    G.support.Connected := by
  have r (v) : G.support.Reachable T.root v := by
    by_cases h : v = T.root
    · subst v; exact .rfl
    exact SimpleGraph.Adj.reachable (G := G.support) ⟨T.edge v,.inl (hs v h)⟩
  let _ : Nonempty V := ⟨T.root⟩
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

theorem dConn : diamond.support.Connected := star_connected dTree (by decide)
theorem bConn : bowtie.support.Connected := star_connected bTree (by decide)

theorem dRank : diamond.cycleRank = 2 := by
  rw [Graph.cycleRank,Graph.components,SimpleGraph.card_connectedComponent_eq_one_iff.mpr dConn]
  decide

theorem bRank : bowtie.cycleRank = 2 := by
  rw [Graph.cycleRank,Graph.components,SimpleGraph.card_connectedComponent_eq_one_iff.mpr bConn]
  decide

variable [Fintype V] [Fintype E] [DecidableEq E]

theorem of_tree (T : RootedTree G) (U : Finset E)
    (hu : ∀ e ∈ U, ∃ v, v ≠ T.root ∧ T.edge v = e)
    (hg : ForestBelow G 3) (hf : Forest G U)
    (hone : ∀ A : Finset E, IsEven G A → A.card = 3 → (A \ U).card = 1)
    (hl : ∀ A : Finset E, IsCircuit G A → A.card ≠ 3 → ∀ e, e ∉ U → e ∈ A) :
    Frame G U 3 := by
  classical
  refine ⟨hg,hf,fun _ h => hone _ (mem_filter.mp (mem_filter.mp h).1).2.2.1
    (mem_filter.mp h).2,hl,fun m w => ?_⟩
  obtain ⟨φ,h⟩ := T.exists_compatible w
  refine ⟨fun v => (φ v).symm,?_⟩
  intro e he i
  obtain ⟨v,hv,rfl⟩ := hu _ he
  dsimp only
  rw [h v hv,Equiv.eq_symm_apply,Equiv.Perm.mul_apply, Equiv.apply_symm_apply]

set_option maxHeartbeats 2000000 in
theorem dFrame : Frame diamond {0,1,2} 3 := by
  apply of_tree dTree
  · decide
  · unfold ForestBelow Leaf; decide
  · unfold Forest Leaf; decide
  · decide
  · unfold IsCircuit; decide

set_option maxHeartbeats 2000000 in
theorem bFrame : Frame bowtie {0,1,2,3} 3 := by
  apply of_tree bTree
  · decide
  · unfold ForestBelow Leaf; decide
  · unfold Forest Leaf; decide
  · decide
  · unfold IsCircuit; decide

theorem bShort (A) (h : IsCircuit bowtie A) : A.card = 3 := by
  revert A
  unfold IsCircuit
  decide

omit [Fintype V] in
private theorem exact_even (G : Graph V E) (S : Finset (Finset E))
    (test : ∀ A, IsEven G A ↔ A ∈ S) (t : ℝ) :
    gas G t = ∑ A ∈ S, t^A.card := by
  unfold gas
  congr 1
  ext A
  simp [test]

theorem dGas (t : ℝ) : gas diamond t = 1 + 2*t^3+t^4 := by
  rw [exact_even diamond {∅,{0,1,3},{0,2,4},{1,2,3,4}} (by decide)]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [show ({0,1,3} : Finset (Fin 5)).card = 3 by decide,
    show ({0,2,4} : Finset (Fin 5)).card = 3 by decide,
    show ({1,2,3,4} : Finset (Fin 5)).card = 4 by decide]
  ring

theorem bGas (t : ℝ) : gas bowtie t = (1+t^3)^2 := by
  rw [exact_even bowtie {∅,{0,1,4},{2,3,5},univ} (by decide)]
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  norm_num [show ({0,1,4} : Finset (Fin 6)).card = 3 by decide,
    show ({2,3,5} : Finset (Fin 6)).card = 3 by decide]
  ring

variable {J : ℝ}

def delta (J : ℝ) := log (1 + 2*tanh J^3 + tanh J^4)

theorem dExcess (h : Small (Fin 5) 3 J) :
    diamond.excess (fun _ => J) 0 (Bethe.pressure diamond 0 (fun _ => J)) = delta J := by
  have := h.pos
  rw [Graph.excess, Bethe.tree_eq _ h.pos.le h.bethe, factor,dGas,
    log_mul (exp_pos _).ne' (by positivity), log_exp,add_sub_cancel_left]
  rfl

theorem bExcess (h : Small (Fin 6) 3 J) :
    bowtie.excess (fun _ => J) 0 (Bethe.pressure bowtie 0 (fun _ => J)) = 2*cycleGain 3 J := by
  have := h.pos
  rw [Graph.excess, Bethe.tree_eq _ h.pos.le h.bethe, factor,bGas,
    log_mul (exp_pos _).ne' (by positivity), log_exp,add_sub_cancel_left,log_pow]
  norm_num [cycleGain]

theorem strict (h : Small (Fin 5) 3 J) : 2*cycleGain 3 J < delta J := by
  have ht := h.pos
  have lt : tanh J < 1 := by
    have hh := mul_le_mul_of_nonneg_right (Hidden.alphabet_ge (Fin 5)) ht.le
    linarith [h.half]
  unfold cycleGain delta
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← log_pow]
  apply log_lt_log (by positivity)
  norm_num
  have hl : tanh J ^ 2 < 1 := by nlinarith
  linarith [mul_lt_mul_of_pos_right hl (pow_pos ht 4)]

theorem dCut (h : Small (Fin 5) 3 J) :
    diamond.CutBound (fun _ => J) 0 (Bethe.pressure diamond 0 (fun _ => J)) := by
  apply dFrame.cut (by decide) h
  rw [dRank,dExcess h]
  simpa using strict h

end IsingGraphCovers.Triangles
