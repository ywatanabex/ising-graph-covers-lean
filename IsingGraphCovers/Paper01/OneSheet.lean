module
public import IsingGraphCovers.Paper01.SplitSpin

/-! Coordinate-free residual moments and their exact reduction to chord tuples. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Faces Residual
open scoped Classical
variable {V E : Type} {m : ℕ} (G : Graph V E)

/-- A section of the projection, i.e. a choice of one point in each fibre
preserved by every edge. For a connected base this is a one-sheet component. -/
def HasSheet (w : Wiring E m) : Prop :=
  ∃ s : V → Fin m, ∀ d, w d (s (G.src d)) = s (G.dst d)

theorem hasSheet_relabel (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) :
    G.HasSheet (G.relabel w g) ↔ G.HasSheet w := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨fun v => (g v).symm (s v), fun d => ?_⟩
    rw [Equiv.eq_symm_apply]
    exact hs d
  · rintro ⟨s,hs⟩
    exact ⟨fun v => g v (s v),fun d => by rw [relabel_step,hs]⟩

variable {G} (T : RootedTree G) [Fintype E]

theorem no_sheet_iff (t : Wiring (Chord T) m) :
    ¬ G.HasSheet (liftTuple T t) ↔ fixed t = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  apply not_congr
  constructor
  · rintro ⟨s,hs⟩
    have eq (k : ℕ) : ∀ v, T.depth v = k → s v = s T.root := by
      induction k with
      | zero =>
        intro v hv
        rw [(T.depth_eq_zero v).mp hv]
      | succ k ih =>
        intro v hv
        have hn : v ≠ T.root := fun he => by
          have := (T.depth_eq_zero v).mpr he
          omega
        have he := hs (T.edge v)
        have ht : liftTuple T t (T.edge v) = 1 :=
          (T.alignedEquiv.symm t).property _ ⟨v,hn,rfl⟩
        rw [ht,Equiv.Perm.one_apply] at he
        rcases T.parent_edge v hn with ⟨a,b⟩|⟨a,b⟩
        · rw [a] at he
          exact he.symm.trans (ih _ (by omega))
        · rw [a] at he
          exact he.trans (ih _ (by omega))
    refine ⟨s T.root,(mem_fixed ..).mpr fun d => ?_⟩
    have step := hs d.val
    rw [eq _ _ rfl, eq _ (G.dst d.val) rfl] at step
    simpa [liftTuple,RootedTree.alignedEquiv,d.property] using step
  · rintro ⟨i,hi⟩
    refine ⟨fun _ => i,fun d => ?_⟩
    by_cases hd : T.IsTreeEdge d
    · simp [liftTuple,RootedTree.alignedEquiv,hd]
    simpa [liftTuple,RootedTree.alignedEquiv,hd] using
      (mem_fixed ..).mp hi ⟨d,hd⟩

variable [Fintype V] [DecidableEq V] [DecidableEq E]
    (G) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

/-- Unconditioned average over all (m!)^|E| labelled wirings, with the
no-section indicator. The exponent uses U_H = log Z_H - m pB. -/
def residualMoment (m : ℕ) (q : ℝ) :=
  mean Finset.univ fun w : Wiring E m =>
    if ¬ G.HasSheet w then exp (q * (log (G.coverZ J h w) - m * pB)) else 0

variable {G}

theorem residual_aligned (m : ℕ) (q : ℝ) :
    G.residualMoment J h pB m q = mean (free (Chord T) m) fun t =>
      exp (q * (log (G.coverZ J h (liftTuple T t)) - m * pB)) := by
  unfold residualMoment
  rw [align_invariant T _ (by intro w g; simp only [hasSheet_relabel, coverZ_relabel])]
  unfold mean free
  rw [Finset.sum_filter]
  simp only [no_sheet_iff]

theorem residual_zero (G : Graph V E) [Nonempty V] (q : ℝ) :
    G.residualMoment J h pB 0 q = 1 := by
  have hn (w : Wiring E 0) : ¬ G.HasSheet w := by
    rintro ⟨s,_⟩
    exact Fin.elim0 (s (Classical.arbitrary V))
  simp [residualMoment, hn, empty_Z, mean, denom]

theorem residual_one (G : Graph V E) (q : ℝ) :
    G.residualMoment J h pB 1 q = 0 := by
  have hn (w : Wiring E 1) : G.HasSheet w :=
    ⟨fun _ => 0, fun _ => Subsingleton.elim ..⟩
  simp [residualMoment, hn, mean]

omit [DecidableEq E] [DecidableEq V] in
theorem tree_of_rank (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    Nonempty (RootedTree G) := by
  have : Nonempty E := by
    apply Fintype.card_pos_iff.mp
    unfold cycleRank components at hr
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr
    omega
  exact ⟨TreeGauge.bfsTree G hc (Classical.choice hc.nonempty)⟩

/-- In particular the logarithm in (R) is a logarithm of a positive number
for all sufficiently large m, even for arbitrary real q. -/
theorem residual_pos (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hm : 2 ≤ m) (q : ℝ) : 0 < G.residualMoment J h pB m q := by
  obtain ⟨T⟩ := tree_of_rank hc hr
  rw [residual_aligned T]
  have hn : (free (Chord T) m).Nonempty := by
    by_contra! he
    have hb := free_half (D := Chord T) (by rw [chords T hc]; exact hr) hm
    norm_num [mean,he] at hb
  exact div_pos (Finset.sum_pos (fun _ _ => exp_pos _) hn) (denom_pos ..)

end IsingGraphCovers.Graph
