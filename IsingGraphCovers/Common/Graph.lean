module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-! One orientation per undirected edge. Edge IDs, including parallel edges,
are retained throughout. Only connectivity forgets multiplicity. -/
@[expose] public section
namespace IsingGraphCovers

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

abbrev Wiring (E : Type) (M : ℕ) := E → Equiv.Perm (Fin M)

variable {V E : Type} {M : ℕ}

namespace Wiring

theorem count (E : Type) [Fintype E] [DecidableEq E] (M : ℕ) :
    Fintype.card (Wiring E M) = M.factorial ^ Fintype.card E := by
  simp [Wiring, Fintype.card_perm]

/-- Swap two images over the single base edge e. Equal indices give the identity. -/
def switch [DecidableEq E] (w : Wiring E M) (e : E) (i j : Fin M) : Wiring E M :=
  fun f => if f = e then w f * Equiv.swap i j else w f

@[simp] theorem switch_twice [DecidableEq E] (w : Wiring E M) (e : E) (i j : Fin M) :
    switch (switch w e i j) e i j = w := by
  funext f
  by_cases hf : f = e <;> simp [switch, hf, mul_assoc]

/-- Evaluate a word in walking order. False is the chosen orientation.
Words can also be used after fixing a spanning tree, with E the generator set. -/
def follow (w : Wiring E M) : List (E × Bool) → Equiv.Perm (Fin M)
  | [] => 1
  | (e, rev) :: l => follow w l * (if rev then (w e)⁻¹ else w e)

theorem follow_append (w : Wiring E M) (u v : List (E × Bool)) :
    follow w (u ++ v) = follow w v * follow w u := by
  induction u with
  | nil => simp [follow]
  | cons a l ih => cases a; simp [follow, ih, mul_assoc]

end Wiring

namespace Graph
variable (G : Graph V E)

/-- Extra hypothesis for the simple bases of the series. -/
def Simple : Prop := ∀ e f, (G.src e = G.src f ∧ G.dst e = G.dst f) ∨
    (G.src e = G.dst f ∧ G.dst e = G.src f) → e = f

def support : SimpleGraph V where
  Adj x y := ∃ e, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)
  symm := by constructor; rintro x y ⟨e,h⟩; exact ⟨e, Or.symm h⟩
  loopless := by
    constructor
    rintro x ⟨e, h | h⟩ <;> exact G.loopless e (h.1.trans h.2.symm)

def lift (w : Wiring E M) : Graph (V × Fin M) (E × Fin M) where
  src a := (G.src a.1, a.2)
  dst a := (G.dst a.1, w a.1 a.2)
  loopless a h := G.loopless a.1 (congrArg Prod.fst h)

abbrev ConnectedWiring (M : ℕ) := {w : Wiring E M // (G.lift w).support.Connected}

noncomputable def components := Nat.card G.support.ConnectedComponent

noncomputable def cycleRank [Fintype E] [Fintype V] :=
  Fintype.card E + G.components - Fintype.card V

/-- In the presence of a cycle the subtraction is exact. No connectedness
of the lift is assumed. -/
theorem cycleRank_lift [Fintype V] [Fintype E] (h : Fintype.card V ≤ Fintype.card E)
    (w : Wiring E M) :
    (G.lift w).cycleRank =
      (Fintype.card E - Fintype.card V) * M + (G.lift w).components := by
  simp only [cycleRank, Fintype.card_prod, Fintype.card_fin, Nat.sub_mul]
  have := Nat.mul_le_mul_right M h
  omega

/-- Change sheet labels at every vertex, not the physical cover. -/
def relabel (w : Wiring E M) (g : V → Equiv.Perm (Fin M)) : Wiring E M :=
  fun e => g (G.dst e) * w e * (g (G.src e))⁻¹

@[simp] theorem relabel_step (w : Wiring E M) (g : V → Equiv.Perm (Fin M))
    (e : E) (i : Fin M) :
    G.relabel w g e (g (G.src e) i) = g (G.dst e) (w e i) := by
  simp [relabel]

end Graph
end IsingGraphCovers
