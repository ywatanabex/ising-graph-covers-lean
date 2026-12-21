module
public import IsingGraphCovers.Paper01.OrbitSpin

/-! Graph connectivity and isomorphism over the base in tree coordinates. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

private theorem test (H : Graph V E) :
    H.support.Connected ↔ Nonempty V ∧
      ∀ P : V → Prop, (∀ e, P (H.dst e) ↔ P (H.src e)) → ∀ x y, P x → P y := by
  constructor
  · intro hc
    refine ⟨hc.nonempty,fun P hp x y => ?_⟩
    obtain ⟨p⟩ := hc.preconnected x y
    induction p with
    | nil => exact id
    | cons h _ ih =>
      apply Function.comp ih
      rcases h with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (hp e).mpr
      exact (hp e).mp
  rintro ⟨hv,h⟩
  refine ⟨fun x y => h (H.support.Reachable x) (fun e => ?_) x y
    SimpleGraph.Reachable.rfl⟩
  have a : H.support.Adj (H.src e) (H.dst e) := ⟨e,.inl ⟨rfl,rfl⟩⟩
  exact ⟨fun h => h.trans a.reachable.symm,fun h => h.trans a.reachable⟩

private theorem relabel_forward (w : Wiring E m) (g : V → Equiv.Perm (Fin m))
    (hc : (G.lift w).support.Connected) : (G.lift (G.relabel w g)).support.Connected := by
  obtain ⟨hv,all⟩ := (test _).mp hc
  refine (test _).mpr ⟨hv,fun P h x y => ?_⟩
  obtain ⟨a,rfl⟩ := (onSheets g).surjective x
  obtain ⟨b,rfl⟩ := (onSheets g).surjective y
  refine all (P ∘ onSheets g) ?_ a b
  rintro ⟨e,i⟩
  simpa [Function.comp_def,Graph.lift,onSheets] using h (e,g (G.src e) i)

theorem connected_relabel (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) :
    (G.lift (G.relabel w g)).support.Connected ↔ (G.lift w).support.Connected := by
  refine ⟨fun h => ?_,relabel_forward w g⟩
  have e : G.relabel (G.relabel w g) (fun v => (g v)⁻¹) = w := by
    funext e
    simp [Graph.relabel,mul_assoc]
  have a := relabel_forward _ (fun v => (g v)⁻¹) h
  rwa [e] at a

variable (T : RootedTree G)

theorem tree_constant {A : Type} (f : V → A)
    (h : ∀ e, T.IsTreeEdge e → f (G.dst e) = f (G.src e)) (v : V) : f v = f T.root := by
  suffices ∀ n, ∀ x, T.depth x = n → f x = f T.root from this _ v rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [(T.depth_eq_zero x).mp hx]
  | succ n ih =>
    intro x hx
    have hn : x ≠ T.root := fun he => by
      have := (T.depth_eq_zero x).mpr he
      omega
    have he := h (T.edge x) ⟨x,hn,rfl⟩
    rcases T.parent_edge x hn with ⟨a,b⟩|⟨a,b⟩
    · rw [a] at he
      exact he.trans (ih _ (by omega))
    rw [a] at he
    exact he.symm.trans (ih _ (by omega))

theorem connected_tuple (w : Wiring (Chord T) m) :
    (G.lift (liftTuple T w)).support.Connected ↔ Single w := by
  rw [test]
  constructor
  · rintro ⟨⟨x,i⟩,h⟩
    refine ⟨Nat.zero_lt_of_lt i.isLt,fun P hp a b =>
      h (fun z => P z.2) ?_ (x,a) (x,b)⟩
    rintro ⟨e,j⟩
    change P (liftTuple T w e j) ↔ P j
    by_cases he : T.IsTreeEdge e
    · simp [liftTuple,RootedTree.alignedEquiv,he]
    simpa [liftTuple,RootedTree.alignedEquiv,he] using hp ⟨e,he⟩ j
  rintro ⟨hm,h⟩
  refine ⟨⟨T.root,⟨0,hm⟩⟩,fun P hp => ?_⟩
  have eq (i : Fin m) (x : V) : P (x,i) = P (T.root,i) := by
    apply tree_constant T (fun v => P (v,i))
    intro e he
    apply propext
    simpa [Graph.lift,liftTuple,RootedTree.alignedEquiv,he] using hp (e,i)
  rintro ⟨x,i⟩ ⟨y,j⟩
  rw [eq i x,eq j y]
  refine h (fun a => P (T.root,a)) ?_ i j
  rintro ⟨e,he⟩ a
  have s := hp (e,a)
  simp only [Graph.lift,eq] at s
  simpa [liftTuple,RootedTree.alignedEquiv,he] using s

end IsingGraphCovers.Orbits
