module
public import IsingGraphCovers.Paper03.FixedPoints
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! The exact two-permutation code in Proposition 4.4. Recognition
uses only A and B. The evaluation identity includes inverse letters. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PairCode
open Equiv Finset
open scoped Classical
variable {r m : ℕ}
abbrev Point (r m : ℕ) := Fin (r+2) × Fin m

def layers {I X : Type} (w : I → Perm X) : Perm (I × X) where
  toFun p := (p.1,w p.1 p.2)
  invFun p := (p.1,(w p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def A (r m : ℕ) : Perm (Point r m) := (finRotate (r+2)).prodCongr (Equiv.refl _)

def slot (j : Fin r) : Fin (r+2) := ⟨j.val+2,by omega⟩

def data (w : Wiring (Fin r) m) (i : Fin (r+2)) : Perm (Fin m) :=
  if h : 2 ≤ i.val then w ⟨i.val-2,by omega⟩ else 1

def B (w : Wiring (Fin r) m) : Perm (Point r m) :=
  (layers (data w)).trans ((Equiv.swap 0 1).prodCongr (Equiv.refl _))

variable (w : Wiring (Fin r) m)

theorem starts (hr : 0 < r) (p : Point r m) : B w p = A r m p ↔ p.1 = 0 := by
  rcases p with ⟨i,x⟩
  by_cases e : i = 0
  · subst i
    simp [A,B,layers,data]
  have ne : (Equiv.swap 0 (1 : Fin (r+2))) i ≠ finRotate _ i := by
    by_cases e' : i = 1
    · subst i
      rw [Equiv.swap_apply_right]
      have b : (1 : Fin (r+2)).val < r+1 := by simp; omega
      have a := finRotate_of_lt b
      exact fun h => by
        have he := congrArg Fin.val (h.trans a)
        simp at he
    rw [Equiv.swap_apply_of_ne_of_ne e e',finRotate_apply]
    exact fun h => one_ne_zero (add_left_cancel ((add_zero i).trans h)).symm
  exact iff_of_false (fun h => ne (congrArg Prod.fst h)) e

theorem rotate (i : Fin (r+2)) (x : Fin m) : (A r m ^ i.val) (0,x) = (i,x) := by
  have aux (k : ℕ) : (A r m ^ k) (0,x) = ((finRotate (r+2))^[k] 0,x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',Perm.mul_apply,ih,Function.iterate_succ_apply']; rfl
  rw [aux,← finCycle_eq_finRotate_iterate]
  simp

def read (a b : Perm (Point r m)) (j : Fin r) :=
  (a ^ (slot j).val)⁻¹ * b * a ^ (slot j).val

theorem letter (j : Fin r) (x : Fin m) :
    read (A r m) (B w) j (0,x) = (0,w j x) := by
  have h : data w (slot j) = w j := by simp [data,slot]
  have s : Equiv.swap 0 1 (slot j) = slot j := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;>
      have t := congrArg Fin.val e <;> simp [slot] at t
  rw [read,Perm.mul_apply,Perm.mul_apply,rotate,Perm.inv_eq_iff_eq,rotate]
  simp [B,layers,s,h]

theorem injective (r m : ℕ) : Function.Injective (@B r m) := by
  intro w v e
  funext j
  apply Equiv.ext
  intro x
  exact congrArg Prod.snd ((letter w j x).symm.trans (by rw [e,letter]))

def run {X : Type} (a : Fin r → Perm X) : List (Fin r × Bool) → Perm X
  | [] => 1
  | (i,d) :: l => run a l * (if d then (a i)⁻¹ else a i)

theorem word (u : List (Fin r × Bool)) (x : Fin m) :
    run (read (A r m) (B w)) u (0,x) = (0,Wiring.follow w u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons z u ih =>
    rcases z with ⟨i,_|_⟩
    · simp [run,Wiring.follow,letter,ih]
    have rev : (read (A r m) (B w) i)⁻¹ (0,x) = (0,(w i)⁻¹ x) := by
      rw [Perm.inv_eq_iff_eq,letter]
      simp
    simp only [run,Wiring.follow,ite_true,Perm.mul_apply,rev,ih]

theorem joint (hr : 0 < r) (W : Finset (List (Fin r × Bool))) :
    #{p : Point r m | B w p = A r m p ∧
      ∀ u ∈ W, run (read (A r m) (B w)) u p = p} =
    #{x : Fin m | ∀ u ∈ W, Wiring.follow w u x = x} := by
  symm
  apply card_bij' (fun x _ => (0,x)) (fun p _ => p.2)
  · intro x hx
    simpa [starts w hr,word] using hx
  · intros; rfl
  · intro p hp
    exact Prod.ext ((starts w hr p).mp (mem_filter.mp hp).2.1).symm rfl
  rintro ⟨i,x⟩ h
  have e := (starts w hr _).mp (mem_filter.mp h).2.1
  change i = 0 at e
  subst i
  simpa [starts w hr,word] using h

end IsingGraphCovers.PairCode
