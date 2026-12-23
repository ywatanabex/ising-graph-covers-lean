module
public import IsingGraphCovers.Paper03.Components
public import IsingGraphCovers.Paper03.Switch

/-! One switch splits a cyclic cover into two cyclic covers. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Finset Equiv Perm Real Orbits Faces Residual
open scoped Classical
variable {m n : ℕ}

def initial (m n : ℕ) : Finset (Fin (m+n)) := univ.filter fun i => i.val < m

def left (m n : ℕ) : Fin m ≃ initial m n where
  toFun i := ⟨⟨i.val,by omega⟩,by simp [initial]⟩
  invFun i := ⟨i.val.val,(mem_filter.mp i.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def right (m n : ℕ) : Fin n ≃ {i // i ∉ initial m n} where
  toFun i := ⟨⟨m+i.val,by omega⟩,by simp [initial]⟩
  invFun i := ⟨i.val.val-m,by have h := i.property; simp [initial] at h; omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel_left ..)
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have h := i.2
    simp [initial] at h
    exact Nat.add_sub_of_le h

private theorem next (i : Fin n) : (finRotate n i).val = if i.val+1 = n then 0 else i.val+1 := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [coe_finRotate]; simp [Fin.ext_iff]

theorem splice (hm : 0 < m) (hn : 0 < n) :
    ∃ i j, finRotate (m+n) * swap i j =
      block (left m n) (right m n) (finRotate m) (finRotate n) := by
  let i : Fin (m+n) := ⟨m-1,by omega⟩
  let j : Fin (m+n) := ⟨m+n-1,by omega⟩
  refine ⟨i,j,?_⟩
  apply Perm.ext
  intro x
  rcases covers (left m n) (right m n) x with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [block,join_left,Perm.mul_apply]
    apply Fin.ext
    simp only [next,swap_apply_def,Fin.ext_iff,left,Equiv.coe_fn_mk,i,j,apply_ite Fin.val]
    split_ifs <;> omega
  rw [block,join_right,Perm.mul_apply]
  apply Fin.ext
  simp only [next,swap_apply_def,Fin.ext_iff,right,Equiv.coe_fn_mk,i,j,apply_ite Fin.val]
  split_ifs <;> omega

variable {V E : Type} {G : Graph V E} (T : RootedTree G)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def energy (J : E → ℝ) (h : ℝ) (n : ℕ) :=
  log (G.coverZ J (fun _ => h) (liftTuple T (fun _ => finRotate n)))

theorem almost_additive (hc : G.support.Connected) (hr : G.cycleRank = 1)
    (J : E → ℝ) (h : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m n, 0 < m → 0 < n →
      |energy T J h (m+n) - (energy T J h m + energy T J h n)| ≤ C := by
  obtain ⟨e,he⟩ := Fintype.card_eq_one_iff.mp ((chords T hc).trans hr)
  refine ⟨4 * |J e.val|,by positivity,fun m n hm hn => ?_⟩
  obtain ⟨i,j,hij⟩ := splice hm hn
  let w (d : ℕ) : Wiring (Chord T) d := fun _ => finRotate d
  have b : Wiring.switch (liftTuple T (w (m+n))) e.val i j =
      liftTuple T (Orbits.join (left m n) (right m n) (w m) (w n)) := by
    funext a
    by_cases ha : T.IsTreeEdge a
    · have ne : a ≠ e.val := fun z => e.property (z ▸ ha)
      simp [Wiring.switch,ne,liftTuple,RootedTree.alignedEquiv,ha]
    have eq : a = e.val := congrArg Subtype.val (he ⟨a,ha⟩)
    subst a
    simp only [Wiring.switch,ite_true,liftTuple,RootedTree.alignedEquiv,Equiv.coe_fn_symm_mk,
      dite_eq_right e.property]
    exact hij
  have a := G.switch_logZ J (liftTuple T (w (m+n))) e.val i j (fun _ => h)
  rw [b,lift_join,pairZ,log_mul (G.coverZ_pos ..).ne' (G.coverZ_pos ..).ne',abs_sub_comm] at a
  exact a

end IsingGraphCovers.Cycles
