module
public import IsingGraphCovers.Paper01.ResidualCriterion

/-! Factorization over actual connected components, including the empty lift. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Piece
open Real Filter Set
open scoped Topology Classical

variable {U D : Type} (H : Graph U D)

abbrev Idx := H.support.ConnectedComponent
def tag (v : U) : Idx H := H.support.connectedComponentMk v
def mark (d : D) := tag H (H.src d)
abbrev Vert (c : Idx H) := {v // tag H v = c}
abbrev Edge (c : Idx H) := {e // mark H e = c}

theorem dst (d : D) : tag H (H.dst d) = mark H d :=
  SimpleGraph.ConnectedComponent.sound
    (SimpleGraph.Adj.reachable (show H.support.Adj (H.dst d) (H.src d) from
      ⟨d,Or.inr ⟨rfl,rfl⟩⟩))

def part (c : Idx H) : Graph (Vert H c) (Edge H c) where
  src d := ⟨H.src d.val,d.property⟩
  dst d := ⟨H.dst d.val,(dst H d.val).trans d.property⟩
  loopless d h := H.loopless d.val (congrArg Subtype.val h)

instance (c : Idx H) : Nonempty (Vert H c) := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨⟨v,rfl⟩⟩

theorem along {Y : Type} (f : U → Y) (h : ∀ d, f (H.src d) = f (H.dst d))
    {a b : U} (h' : H.support.Reachable a b) : f a = f b := by
  apply h'.elim
  intro p
  clear h'
  induction p with
  | nil => rfl
  | cons ha _ ih =>
    obtain ⟨d,⟨h1,h2⟩|⟨h1,h2⟩⟩ := ha
    · subst_vars
      exact (h d).trans ih
    · subst_vars
      exact (h d).symm.trans ih

theorem part_conn (c : Idx H) : (part H c).support.Connected := by
  constructor
  intro a b
  have h : H.support.Reachable a.val b.val :=
    SimpleGraph.ConnectedComponent.exact (a.property.trans b.property.symm)
  let f := fun v : U => if hv : tag H v = c then
    tag (part H c) ⟨v,hv⟩ else tag (part H c) a
  have he (d : D) : f (H.src d) = f (H.dst d) := by
    unfold f
    by_cases hd : mark H d = c
    · rw [dite_eq_left (show tag H (H.src d) = c from hd),dite_eq_left ((dst H d).trans hd)]
      exact (dst (part H c) ⟨d,hd⟩).symm
    rw [dite_eq_right (show tag H (H.src d) ≠ c from hd),dite_eq_right (by rw [dst];exact hd)]
  have p := along H f he h
  unfold f at p
  rw [dite_eq_left a.property,dite_eq_left b.property] at p
  exact SimpleGraph.ConnectedComponent.exact p

variable [Fintype U] [Fintype D] [DecidableEq U]

def componentSpin : Spin U ≃ (∀ c : Idx H, Spin (Vert H c)) where
  toFun s _ x := s x.val
  invFun u v := u (tag H v) ⟨v,rfl⟩
  left_inv _ := rfl
  right_inv u := by
    funext c x
    obtain ⟨v,hv⟩ := x
    subst c
    rfl

theorem factor (J : D → ℝ) (h : U → ℝ) :
    H.Z J h = ∏ c : Idx H, (part H c).Z (fun d => J d.val) (fun v => h v.val) := by
  unfold Graph.Z
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (componentSpin H)
  intro s
  rw [← exp_sum, Finset.sum_add_distrib]
  unfold Graph.interaction
  rw [← Fintype.sum_fiberwise (mark H), ← Fintype.sum_fiberwise (tag H) (fun v => h v * sign (s v))]
  rfl

theorem factor_log (J : D → ℝ) (h : U → ℝ) :
    log (H.Z J h) = ∑ c : Idx H, log ((part H c).Z (fun d => J d.val) (fun v => h v.val)) := by
  rw [factor,log_prod (fun c _ => ((part H c).Z_pos ..).ne')]

end IsingGraphCovers.Piece
