module
public import IsingGraphCovers.Paper01.Pointing

/-! Multiplicativity on two arbitrary blocks of an aligned Ising cover. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

variable {S : Finset (Fin m)} (l : Fin d ≃ S) (r : Fin k ≃ {i // i ∉ S})

def pairSpin : Spin (V × Fin m) ≃ Spin (V × Fin d) × Spin (V × Fin k) where
  toFun s := (fun a => s (a.1,l a.2),fun a => s (a.1,r a.2))
  invFun p a := Sum.elim (fun i => p.1 (a.1,i)) (fun i => p.2 (a.1,i)) ((glue l r).symm a.2)
  left_inv s := by
    funext a
    rcases a with ⟨x,i⟩
    obtain ⟨b|b,rfl⟩ := (glue l r).surjective i <;> simp <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext a
      change Sum.elim _ _ ((glue l r).symm (glue l r (.inl a.2))) = _
      simp
    funext a
    change Sum.elim _ _ ((glue l r).symm (glue l r (.inr a.2))) = _
    simp

theorem pairSum {A : Type} [Fintype A] (f : A × Fin m → ℝ) :
    ∑ a, f a = (∑ b : A × Fin d, f (b.1,l b.2)) + ∑ b : A × Fin k, f (b.1,r b.2) := by
  rw [Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right (fun b : A × Fin d => f (b.1,l b.2)),
    Fintype.sum_prod_type_right (fun b : A × Fin k => f (b.1,r b.2)),
    ← (glue l r).sum_comp (fun i => ∑ a, f (a,i)), Fintype.sum_sum_type]
  rfl

theorem pairZ [Fintype V] [Fintype E] [DecidableEq V] (J : E → ℝ) (h : V → ℝ)
    (u : Wiring E d) (v : Wiring E k) :
    G.coverZ J h (join l r u v) = G.coverZ J h u * G.coverZ J h v := by
  let b {n : ℕ} (w : Wiring E n) (s : Spin (V × Fin n)) :=
    exp ((G.lift w).interaction (fun a => J a.1) s + ∑ a, h a.1 * sign (s a))
  change ∑ s, b (join l r u v) s = (∑ s, b u s) * ∑ s, b v s
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : Spin (V × Fin d) × Spin (V × Fin k) => b u p.1 * b v p.2)]
  refine Fintype.sum_equiv (pairSpin l r) _ _ fun s => ?_
  simp only [b,pairSpin,Equiv.coe_fn_mk,Graph.interaction]
  rw [← exp_add,exp_eq_exp,pairSum l r,pairSum l r (A := V)]
  simp only [Graph.lift,join_left,join_right]
  ring

include l r in
theorem size_eq : m = d+k := by
  simpa using (Fintype.card_congr (glue l r)).symm

variable (T : RootedTree G)

theorem lift_join (u : Wiring (Chord T) d) (v : Wiring (Chord T) k) :
    liftTuple T (join l r u v) = join l r (liftTuple T u) (liftTuple T v) := by
  funext e
  by_cases he : T.IsTreeEdge e
  · apply Equiv.ext
    intro i
    rcases covers l r i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [join_left]
      simp [liftTuple,RootedTree.alignedEquiv,he]
    rw [join_right]
    simp [liftTuple,RootedTree.alignedEquiv,he]
  simp [liftTuple,RootedTree.alignedEquiv,he,join]

variable [Fintype E] [Fintype V] [DecidableEq V] (J : E → ℝ) (h : V → ℝ) (pB t : ℝ) (N : ℕ)

def excessSum (m : ℕ) (w : Wiring (Chord T) m) :=
  log (G.coverZ J h (liftTuple T w)) - m*pB

theorem excess_join (u : Wiring (Chord T) d) (v : Wiring (Chord T) k) :
    excessSum T J h pB m (join l r u v) =
      excessSum T J h pB d u + excessSum T J h pB k v := by
  have sz : (m:ℝ) = d + (k:ℝ) := by exact_mod_cast size_eq l r
  unfold excessSum
  rw [lift_join,pairZ,log_mul (G.coverZ_pos ..).ne' (G.coverZ_pos ..).ne',sz]
  ring

def mass (m : ℕ) (w : Wiring (Chord T) m) :=
  exp ((t * excessSum T J h pB m w - ((G.cycleRank:ℝ)-1)*m) * log N)

theorem split_mass : Splits (mass T J h pB t N) := by
  intro m d k S l r u v
  have sz : (m:ℝ) = d + (k:ℝ) := by exact_mod_cast size_eq l r
  unfold mass
  rw [← exp_add,exp_eq_exp,excess_join,sz]
  ring

end IsingGraphCovers.Orbits
