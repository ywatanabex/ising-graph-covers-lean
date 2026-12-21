module
public import IsingGraphCovers.Paper01.ResidualCriterion

/-! A sheetwise rank bound. Values on the root fibre and differences on
exposed edges determine a Boolean function on the whole lift. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set
open scoped Topology Classical

open Faces
variable {V E : Type} {G : Graph V E} {m R : ℕ} {w : Wiring E m} {S : Inputs E m}

private theorem along {x y : V × Fin m} (p : Route G w S R x y) (P : V × Fin m → Prop)
    (hp : ∀ a : E × Fin m, a ∉ S →
      (P (G.src a.1,a.2) ↔ P (G.dst a.1,w a.1 a.2))) : P x ↔ P y := by
  induction p with
  | stay => rfl
  | fwd h _ ih => exact (hp _ h).trans ih
  | bwd h _ ih => exact (hp _ h).symm.trans ih

private theorem recover (T : RootedTree G) (s : Short G w R S)
    (P : V × Fin m → Prop) (root : ∀ i, P (T.root,i))
    (hp : ∀ a : E × Fin m, a ∉ S →
      (P (G.src a.1,a.2) ↔ P (G.dst a.1,w a.1 a.2))) :
    ∀ x, P x := by
  have step (e : E) : (∀ i, P (G.src e,i)) ↔ (∀ i, P (G.dst e,i)) := by
    have link (i : Fin m) : P (G.src e,i) ↔ P (G.dst e,w e i) := by
      by_cases h : (e,i) ∈ S
      · exact along (s _ h) P hp
      exact hp _ h
    exact ⟨fun H i => by
      obtain ⟨j,rfl⟩ := (w e).surjective i
      exact (link j).mp (H j),fun H i => (link i).mpr (H _)⟩
  have all (k : ℕ) : ∀ v, T.depth v = k → ∀ i, P (v,i) := by
    induction k with
    | zero =>
      intro v h
      rw [(T.depth_eq_zero v).mp h]
      exact root
    | succ k ih =>
      intro v h
      have hn : v ≠ T.root := fun he => by
        have := (T.depth_eq_zero v).mpr he
        omega
      have e := step (T.edge v)
      rcases T.parent_edge v hn with ⟨a,b⟩|⟨a,b⟩
      · rw [a] at e
        exact e.mp (ih _ (by omega))
      rw [a] at e
      exact e.mpr (ih _ (by omega))
  exact fun x => all _ _ rfl x.2

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem capacity_rank (T : RootedTree G) (hc : G.support.Connected) (w : Wiring E m) (R : ℕ) :
    capacity G w R ≤ G.cycleRank * m := by
  obtain ⟨S,s,eq⟩ := attained G w R
  let f : Spin (V × Fin m) → Spin (Fin m) × Spin ↥(Sᶜ) :=
    fun u => (fun i => u (T.root,i), fun a =>
      u (G.src a.val.1,a.val.2) ^^ u (G.dst a.val.1,w a.val.1 a.val.2))
  have inj : Function.Injective f := by
    intro u v h
    funext x
    refine recover T s (fun z => u z = v z) (congrFun (congrArg Prod.fst h)) ?_ x
    intro a ha
    have he := congrFun (congrArg Prod.snd h) (⟨a,Finset.mem_compl.mpr ha⟩ : ↥(Sᶜ))
    dsimp only [f] at he ⊢
    exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a = c ↔ b = d) by decide) _ _ _ _ he
  have count := Fintype.card_le_of_injective f inj
  have sub := S.card_le_univ
  simp only [Spin,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,Finset.card_compl,← pow_add] at count
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count
  rw [← eq,Graph.cycleRank,Graph.components,SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc,
    Nat.sub_mul,Nat.add_mul,one_mul]
  rw [Fintype.card_prod,Fintype.card_fin] at sub
  omega

end IsingGraphCovers.Hidden
