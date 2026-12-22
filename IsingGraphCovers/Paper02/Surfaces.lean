module
public import IsingGraphCovers.Paper02.SurfaceWindow
public import IsingGraphCovers.Paper02.CoverBound
public import IsingGraphCovers.Paper01.LeadingLaw

/-! Part II, Theorem D. The entropy formula is an input. The finite-sheet
exponent is the cycle rank of the selected connected lift. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Surfaces
open Real Set

section CycleRank
variable {V E : Type} (G : Graph V E)

theorem components_eq_one_iff : G.components = 1 ↔ G.support.Connected :=
  SimpleGraph.card_connectedComponent_eq_one_iff

/-- The projection of a cover to its base is a graph homomorphism. -/
def liftProj {M : ℕ} (w : Wiring E M) : (G.lift w).support →g G.support where
  toFun := Prod.fst
  map_rel' := by
    rintro a b ⟨e, h | h⟩
    · exact ⟨e.1, Or.inl ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩⟩
    · exact ⟨e.1, Or.inr ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩⟩

/-- A connected cover has a connected base. -/
theorem connected_of_lift {M : ℕ} {w : Wiring E M} (hw : (G.lift w).support.Connected) :
    G.support.Connected := by
  obtain ⟨⟨_, i⟩⟩ := hw.nonempty
  refine hw.map (liftProj G w) fun v => ⟨(v, i), rfl⟩

theorem cycleRank_of_connected [Fintype V] [Fintype E] (hG : G.support.Connected) :
    G.cycleRank = Fintype.card E + 1 - Fintype.card V := by
  rw [Graph.cycleRank, (components_eq_one_iff G).mpr hG]

/-- **Cycle rank of a connected cover.** A connected
`M`-sheeted cover of a base with `|V| ≤ |E|` has cycle rank `1 + M (r - 1)`,
where `r` is the cycle rank of the base. -/
theorem cycleRank_connected_lift [Fintype V] [Fintype E]
    (h : Fintype.card V ≤ Fintype.card E) {M : ℕ} (w : Wiring E M)
    (hw : (G.lift w).support.Connected) :
    (G.lift w).cycleRank = 1 + M * (G.cycleRank - 1) := by
  rw [G.cycleRank_lift h w, (components_eq_one_iff (G.lift w)).mpr hw,
    cycleRank_of_connected G (connected_of_lift G hw)]
  have : Fintype.card E + 1 - Fintype.card V - 1 = Fintype.card E - Fintype.card V := by
    omega
  rw [this, mul_comm, add_comm]

end CycleRank
theorem sheet_row {r m : ℝ} (hm : m ≠ 0) :
    (r - 1 + 1 / m) - r + 1 = 1 / m ∧ (r - 1 + 1 / m) / ((r - 1 + 1 / m) - r + 1) =
      1 + m * (r - 1) := by
  constructor
  · ring
  · field_simp
    ring

/-- The exponent of the surface table is the cycle rank of the selected
connected cover: for a connected `M`-sheeted cover `H` of a connected base of
cycle rank `r` with `|V| ≤ |E|`, `r_H = I / (I - r + 1)` at `I = r - 1 + 1/M`. -/
theorem cycleRank_eq_ratio {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (h : Fintype.card V ≤ Fintype.card E) {M : ℕ} (w : Wiring E M)
    (hw : (G.lift w).support.Connected) :
    let r : ℝ := G.cycleRank
    let I := r - 1 + 1 / (M : ℝ)
    ((G.lift w).cycleRank : ℝ) = I / (I - r + 1) := by
  intro r I
  have hG := connected_of_lift G hw
  have hM : (M : ℝ) ≠ 0 := by
    obtain ⟨⟨_, i⟩⟩ := hw.nonempty
    exact Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hr1 : 1 ≤ G.cycleRank := by
    rw [cycleRank_of_connected G hG]; omega
  rw [(sheet_row hM).2, cycleRank_connected_lift G h w hw]
  push_cast [hr1]
  ring

open Ensemble Filter Faces Orbits Residual
open scoped Classical Topology

def surfaceScore (r I : ℝ) := score 0 I (I-r+1) (r-1)
def reference (I a : ℝ) (n : ℕ) := I/a * log (size n)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {a p : ℝ}

theorem selected_lift {m : ℕ} (w : Wiring E m) (hw : (G.lift w).support.Connected)
    (hr : 2 ≤ G.cycleRank) (ha : 0 < a)
    (H : Formula (fun n => G.allCovers J h (n+1))
      (reference (G.cycleRank-1+1/(m:ℝ)) a) p a
      (surfaceScore G.cycleRank (G.cycleRank-1+1/(m:ℝ)))) :
    let D : ℝ := (G.lift w).cycleRank
    ∃ x ∈ Ioo (0:ℝ) (1/D), log x = D*(x-1) ∧
      CoexistenceWindow (fun n => G.allCovers J h (n+1))
        (fun n => reference (G.cycleRank-1+1/(m:ℝ)) a n +
          ((1/(m:ℝ))*log x + (G.cycleRank-1)*log (1-x))/a) (p+a*x) (p+a) := by
  obtain ⟨⟨_,i⟩⟩ := hw.nonempty
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have hv : Fintype.card V ≤ Fintype.card E := by
    rw [cycleRank_of_connected G (connected_of_lift G hw)] at hr
    omega
  have hr' : (1:ℝ) < G.cycleRank := by exact_mod_cast hr
  unfold surfaceScore at H
  rw [(sheet_row (r := (G.cycleRank:ℝ)) hm.ne').1] at H
  have rank := cycleRank_eq_ratio G hv w hw
  dsimp only at rank ⊢
  rw [rank,(sheet_row hm.ne').2]
  exact H.finite_sheet (G.covers_bounded J h) ha hr' hm

omit [DecidableEq V] in
/-- A cyclic permutation on a single chord suffices at every degree. -/
theorem connected_states [DecidableEq E] (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (n : ℕ) : Nonempty (G.ConnectedWiring (n+1)) := by
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Chord T) from
    (by rw [chords T hc]; omega))
  let u : Wiring (Chord T) (n+1) := fun _ => finRotate _
  refine ⟨⟨liftTuple T u,(connected_tuple ..).mpr ⟨Nat.succ_pos _,?_⟩⟩⟩
  intro Q hQ
  exact (cyclic_single (Nat.succ_pos n)).2 Q (fun _ i => hQ b i)

theorem torus_both [DecidableEq E] (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : 0 < a)
    (H : Formula (fun n => G.allCovers J h (n+1))
      (reference (G.cycleRank-1) a) p a (surfaceScore G.cycleRank (G.cycleRank-1)))
    (K : Formula (fun n => G.connectedCovers J h (n+1))
      (reference (G.cycleRank-1) a) p a (surfaceScore G.cycleRank (G.cycleRank-1))) :
    let c := fun n => reference (G.cycleRank-1) a n - (G.cycleRank-1)/a
    CoexistenceWindow (fun n => G.allCovers J h (n+1)) c p (p+a) ∧
    CoexistenceWindow (fun n => G.connectedCovers J h (n+1)) c p (p+a) := by
  let _inst : ∀ n, Nonempty (G.ConnectedWiring (n+1)) := connected_states hc hr
  have hr' : (1:ℝ) < G.cycleRank := by exact_mod_cast hr
  unfold surfaceScore at H K
  rw [show (G.cycleRank:ℝ)-1-G.cycleRank+1 = 0 by ring] at H K
  simpa only [neg_div,sub_eq_add_neg] using And.intro
    (H.torus (G.covers_bounded J h) ha hr') (K.torus (G.connected_bounded J h) ha hr')

end IsingGraphCovers.Surfaces
