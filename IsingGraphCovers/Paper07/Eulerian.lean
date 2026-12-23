module

public import IsingGraphCovers.Paper07.Sectors
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic

/-! Part VII. Counting Eulerian edge sets.

`BP.Eulerian G S` (every vertex meets an even number of edges of `S`, through
the darts pointing into it; loops are excluded by `Graph`, parallel edges are
counted separately) is the kernel of the boundary map
`∂ : 𝔽₂^E → 𝔽₂^V`, `∂ 1_e = 1_{src e} + 1_{dst e}`. We count it by
rank–nullity. The transpose `∂ᵀ f e = f (src e) + f (dst e)` has kernel the
functions constant on the connected components of `G.support`, so
`rank ∂ = rank ∂ᵀ = |V| - c` and the kernel of `∂` has dimension
`|E| - |V| + c`.

* `card_eulerian`: `#{S | Eulerian G S} = 2 ^ G.cycleRank`, where
  `G.cycleRank = |E| + c - |V|` and `c = G.components` (the same convention as
  `Graph.cycleRank_lift`). No connectedness and no `|V| ≤ |E|` is assumed; the
  truncated subtraction is shown to be exact (`card_vertex_le`).
* `card_eulerian_connected`: for connected `G.support`, `2 ^ (|E| + 1 - |V|)`.
* `card_realRoot_eq_pow`, `real_rate_of_sectors'`: `BP.card_realRoot_eq` and
  `BP.real_rate_of_sectors` without the cycle-space count as a hypothesis. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Eulerian
open Finset BP

variable {V E : Type} (G : Graph V E) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The incidence matrix over `𝔽₂`: column `e` is `1_{src e} + 1_{dst e}`. -/
def incidence : Matrix V E (ZMod 2) :=
  fun v e => (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)

omit [Fintype E] [DecidableEq E] in
theorem incidence_transpose_mulVec (f : V → ZMod 2) (e : E) :
    (incidence G).transpose.mulVec f e = f (G.src e) + f (G.dst e) := by
  simp [Matrix.mulVec, dotProduct, incidence, add_mul, sum_add_distrib]

private theorem add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- Functions annihilated by `∂ᵀ` are constant along walks of `G.support`. -/
private theorem eq_of_walk {f : V → ZMod 2} (hf : ∀ e, f (G.src e) = f (G.dst e))
    {u w : V} (p : G.support.Walk u w) : f u = f w := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · rw [← h1, hf e, h2, ih]
    · rw [← h2, ← hf e, h1, ih]

omit [Fintype E] [DecidableEq E] in
/-- The kernel of `∂ᵀ` is the space of functions constant on components. -/
theorem ker_transpose :
    LinearMap.ker (incidence G).transpose.mulVecLin =
      LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) G.support.connectedComponentMk) := by
  ext f
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
  constructor
  · intro hf
    have hf' : ∀ e, f (G.src e) = f (G.dst e) := fun e => by
      have := congrFun hf e
      rwa [incidence_transpose_mulVec, Pi.zero_apply, add_eq_zero_iff] at this
    refine ⟨SimpleGraph.ConnectedComponent.lift f fun u w p _ => eq_of_walk G hf' p, ?_⟩
    funext v
    simp [LinearMap.funLeft_apply]
  · rintro ⟨g, rfl⟩
    funext e
    rw [incidence_transpose_mulVec, Pi.zero_apply, add_eq_zero_iff]
    simp only [LinearMap.funLeft_apply]
    exact congrArg g (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ⟨e, Or.inl ⟨rfl, rfl⟩⟩))

omit [Fintype E] [DecidableEq E] in
theorem finrank_ker_transpose :
    Module.finrank (ZMod 2) (LinearMap.ker (incidence G).transpose.mulVecLin) =
      G.components := by
  classical
  rw [ker_transpose, LinearMap.finrank_range_of_inj
      (LinearMap.funLeft_injective_of_surjective _ _ _
        fun c => c.ind fun v => ⟨v, rfl⟩),
    Module.finrank_fintype_fun_eq_card, Graph.components, Nat.card_eq_fintype_card]

omit [DecidableEq E] in
/-- `rank ∂ = |V| - c`. -/
theorem rank_incidence : (incidence G).rank + G.components = Fintype.card V := by
  have h := (incidence G).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, finrank_ker_transpose,
    Module.finrank_fintype_fun_eq_card] at h
  exact h

omit [DecidableEq E] in
/-- A spanning forest has `|V| - c ≤ |E|` edges; here from `rank ∂ ≤ |E|`. -/
theorem card_vertex_le : Fintype.card V ≤ Fintype.card E + G.components := by
  have := (incidence G).rank_le_card_width
  have := rank_incidence G
  omega

omit [DecidableEq E] in
theorem finrank_ker_incidence :
    Module.finrank (ZMod 2) (LinearMap.ker (incidence G).mulVecLin) = G.cycleRank := by
  have h := (incidence G).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h
  have := rank_incidence G
  unfold Graph.cycleRank
  omega

/-- The indicator vector of an edge set. -/
def indicator (S : Finset E) : E → ZMod 2 := fun e => if e ∈ S then 1 else 0

theorem indicator_bijective : Function.Bijective (indicator (E := E)) := by
  refine ⟨fun S T h => ?_, fun x => ⟨univ.filter fun e => x e = 1, ?_⟩⟩
  · ext e
    have := congrFun h e
    simp only [indicator] at this
    by_cases hS : e ∈ S <;> by_cases hT : e ∈ T <;> simp_all
  · funext e
    simp only [indicator, mem_filter, mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (x e) with h0 | h1
      · exact h0.symm
      · exact absurd h1 h

omit [Fintype V] in
theorem eulerian_iff (S : Finset E) :
    Eulerian G S ↔ (incidence G).mulVec (indicator S) = 0 := by
  rw [Eulerian, funext_iff]
  refine forall_congr' fun v => ?_
  rw [← ZMod.natCast_eq_zero_iff_even, natCast_card_filter, Pi.zero_apply]
  suffices h : ∑ d : Dart E, (if head G d = v ∧ d.1 ∈ S then (1 : ZMod 2) else 0) =
      (incidence G).mulVec (indicator S) v by rw [h]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, head, ite_true, Bool.false_eq_true, ite_false]
  simp only [Matrix.mulVec, dotProduct, incidence, indicator]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp_all

/-- Eulerian edge sets correspond to the kernel of `∂`. -/
def eulerianEquiv :
    {S : Finset E // Eulerian G S} ≃ LinearMap.ker (incidence G).mulVecLin :=
  (Equiv.ofBijective _ indicator_bijective).subtypeEquiv fun S => by
    rw [eulerian_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]; rfl

/-- **Cycle-space count.** The number of Eulerian edge sets (every vertex has even
degree in `S`; parallel edges counted separately) is `2 ^ (|E| + c - |V|)`,
`c` the number of connected components of `G.support`. -/
theorem natCard_eulerian : Nat.card {S : Finset E // Eulerian G S} = 2 ^ G.cycleRank := by
  rw [Nat.card_congr (eulerianEquiv G), Module.natCard_eq_pow_finrank (K := ZMod 2),
    finrank_ker_incidence, Nat.card_zmod]

open scoped Classical in
/-- The same count in the form of the hypothesis of `BP.real_rate_of_sectors`. -/
theorem card_eulerian :
    (univ.filter fun S : Finset E => Eulerian G S).card = 2 ^ G.cycleRank := by
  rw [← natCard_eulerian G, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Connected case: `2 ^ (|E| + 1 - |V|)`, with `|V| ≤ |E| + 1`. -/
theorem natCard_eulerian_connected (hG : G.support.Connected) :
    Nat.card {S : Finset E // Eulerian G S} = 2 ^ (Fintype.card E + 1 - Fintype.card V) ∧
      Fintype.card V ≤ Fintype.card E + 1 := by
  have hc : G.components = 1 := SimpleGraph.card_connectedComponent_eq_one_iff.mpr hG
  have h := card_vertex_le G
  rw [hc] at h
  refine ⟨?_, h⟩
  rw [natCard_eulerian, Graph.cycleRank, hc]

/-- Given `SignedRoots` and `OnePerSector`, the number of admissible real BP roots is `2 ^ cycleRank`. -/
theorem card_realRoot_eq_pow (a : E → ℝ) (b : V → ℝ) (hb : ∀ v, 0 < b v)
    (hsigned : SignedRoots G a b) (h1 : OnePerSector G a b) :
    Nat.card (RealRoot G a b) = 2 ^ G.cycleRank :=
  (card_realRoot_eq G a b hb hsigned h1).trans (card_eulerian G)

/-- On an `M`-sheeted lift with `|V| ≤ |E|`, signed roots and one root per
Eulerian sector give `log₂ N_ℝ / M = (|E| - |V|) + c(lift) / M`. -/
theorem real_rate_of_sectors' {M : ℕ} [NeZero M] (w : Wiring E M)
    (h : Fintype.card V ≤ Fintype.card E) (a : E × Fin M → ℝ) (b : V × Fin M → ℝ)
    (hb : ∀ v, 0 < b v) (hsigned : SignedRoots (G.lift w) a b)
    (h1 : OnePerSector (G.lift w) a b) :
    Real.log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / Real.log 2 / M =
      ((Fintype.card E - Fintype.card V : ℕ) : ℝ) + ((G.lift w).components : ℝ) / M :=
  real_rate_of_sectors G w h a b hb hsigned h1 (card_eulerian (G.lift w))

end IsingGraphCovers.Eulerian
