module
public import IsingGraphCovers.Paper01.Pieces

/-! All fibres in a component of a lift have the same size. Without a
section this gives at least two sheets, hence rank at least 2r−1. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Piece
open Real Filter Set
open scoped Topology Classical

variable {V E : Type} {m : ℕ} (G : Graph V E) (w : Wiring E m)
    (c : Idx (G.lift w))

abbrev fibre (v : V) := {i : Fin m // tag (G.lift w) (v,i) = c}

private def transport (e : E) : fibre G w c (G.src e) ≃ fibre G w c (G.dst e) :=
  (w e).subtypeEquiv (fun i => by
    have h : tag (G.lift w) (G.dst e,w e i) = tag (G.lift w) (G.src e,i) :=
      dst (G.lift w) (e,i)
    rw [h])

private theorem count {α : Type} [Fintype α] {Y : Type} (f : α × Fin m → Y)
    (y : Y) (d : ℕ) (h : ∀ a, Fintype.card {i // f (a,i) = y} = d) :
    Fintype.card {x // f x = y} = Fintype.card α * d := by
  let eqv : (Σ a : α,{i // f (a,i) = y}) ≃ {x // f x = y} :=
    { toFun p := ⟨(p.1,p.2.val),p.2.property⟩
      invFun x := ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← Fintype.card_congr eqv,Fintype.card_sigma]
  simp [h]

variable [Fintype V] [Fintype E]

theorem sizes (hc : G.support.Connected) (hn : ¬G.HasSheet w) :
    ∃ d : ℕ, 2 ≤ d ∧
      Fintype.card (Vert (G.lift w) c) = Fintype.card V * d ∧
      Fintype.card (Edge (G.lift w) c) = Fintype.card E * d := by
  let v₀ := Classical.choice hc.nonempty
  let d := Fintype.card (fibre G w c v₀)
  have all (v : V) : Fintype.card (fibre G w c v) = d :=
    along G (fun v => Fintype.card (fibre G w c v))
      (fun e => Fintype.card_congr (transport G w c e)) (hc.preconnected v v₀)
  have hv : Fintype.card (Vert (G.lift w) c) = Fintype.card V * d :=
    count (tag (G.lift w)) c d all
  refine ⟨d,?_,hv,count (mark (G.lift w)) c d (fun e => all (G.src e))⟩
  have pos := Fintype.card_pos (α := Vert (G.lift w) c)
  rw [hv] at pos
  have dh := Nat.pos_of_mul_pos_left pos
  by_contra! h
  have h1 (v) : Fintype.card (fibre G w c v) = 1 := (all v).trans (by omega)
  choose s hs using fun v => Fintype.card_eq_one_iff.mp (h1 v)
  exact hn ⟨fun v => (s v).val, fun e =>
    congrArg Subtype.val (hs _ (transport G w c e (s _)))⟩

theorem rank (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (hn : ¬ G.HasSheet w) :
    2 * Fintype.card V ≤ Fintype.card (Vert (G.lift w) c) ∧
      Fintype.card (Vert (G.lift w) c) + 2*(G.cycleRank-1) ≤
        Fintype.card (Edge (G.lift w) c) := by
  obtain ⟨d,hd,hv,he⟩ := sizes G w c hc hn
  rw [hv,he]
  have hr' : Fintype.card E = Fintype.card V + (G.cycleRank-1) := by
    unfold Graph.cycleRank Graph.components at *
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr ⊢
    omega
  rw [hr',Nat.add_mul]
  constructor
  · rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hd
  rw [Nat.mul_comm 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _

end IsingGraphCovers.Piece
