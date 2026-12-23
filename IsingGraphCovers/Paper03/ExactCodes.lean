module
public import IsingGraphCovers.Paper03.Frames

/-! Exact labelled counts for the two-letter and colour constructions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers
open Equiv Finset Frames
open scoped Classical
variable {r m d : ℕ}

namespace Frames
def label (p a : Perm (Cells d m)) := p * a * p⁻¹

theorem at_point (p a : Perm (Cells d m)) (x : Cells d m) :
    label p a (p x) = p (a x) := by simp [label]

theorem cancel (p : Perm (Cells d m)) : Function.Injective (label p) := by
  intro a b e
  exact mul_left_cancel (mul_right_cancel e)

theorem change (p : Perm (Cells d m)) (σ : Perm (Fin m)) {a b : Perm (Cells d m)}
    (h : ∀ i x, let z := a (i,x); (z.1,σ z.2) = b (i,σ x)) :
    label (renumber p σ) a = label p b := by
  apply Perm.ext
  intro z
  obtain ⟨⟨i,x⟩,rfl⟩ := (renumber p σ).surjective z
  rw [at_point]
  change p ((a (i,x)).1,σ (a (i,x)).2) = label p b (p (i,σ x))
  rw [at_point,h]

theorem turn_change (p : Perm (Cells d m)) (σ : Perm (Fin m)) :
    label (renumber p σ) (turn d m) = label p (turn d m) :=
  change p σ fun _ _ => rfl
end Frames

namespace PairCode

def encode (p : Perm (Point r m)) (w : Wiring (Fin r) m) :=
  (label p (A r m),label p (B w))

def conjugate (σ : Perm (Fin m)) (w : Wiring (Fin r) m) : Wiring (Fin r) m :=
  fun i => σ * w i * σ⁻¹

theorem exact_pairs (hr : 0 < r) (S : Finset (Wiring (Fin r) m))
    (hs : ∀ σ w, w ∈ S → conjugate σ w ∈ S) :
    (output encode S).card * m.factorial = ((r+2)*m).factorial * S.card := by
  apply exact_output encode S (fun y => scan y.1 (fun x => y.2 x = y.1 x))
  · intro p w
    apply scan_eq
    intro x
    simp only [encode,at_point,Equiv.apply_eq_iff_eq,starts w hr]
  · intro p w v h
    exact injective _ _ (cancel p (congrArg Prod.snd h))
  intro p σ w hw
  refine ⟨_,hs σ w hw,Prod.ext (turn_change p σ) ?_⟩
  apply Frames.change
  intro i x
  have e : σ (data w i x) = data (conjugate σ w) i (σ x) := by
    unfold data
    split <;> simp [conjugate]
  simp [B,layers,e]

end PairCode

namespace Colour
open PairCode
variable {k : ℕ}
abbrev Input (r m k : ℕ) := Wiring (Fin r) m × (Fin m → Fin k → Bool)
abbrev Y (r m k : ℕ) := Perm (Cells 3 m) × Perm (Cells 3 m) ×
    (Fin r → Perm (Cells 3 m)) × (Fin k → Perm (Cells 3 m))

def mark (m : ℕ) : Perm (Cells 3 m) := (swap 1 2).prodCongr (Equiv.refl _)

theorem first (x : Cells 3 m) : mark m x = x ↔ x.1 = 0 := by
  rcases x with ⟨i,x⟩
  fin_cases i <;> simp [mark]; decide

def old (g : Perm (Fin m)) : Perm (Cells 3 m) :=
  layers fun i => if i = 0 then g else 1

def bit (c : Fin m → Bool) : Perm (Cells 3 m) where
  toFun x := ((if c x.2 then swap 0 1 else Equiv.refl _) x.1,x.2)
  invFun x := ((if c x.2 then swap 0 1 else Equiv.refl _) x.1,x.2)
  left_inv x := by cases h : c x.2 <;> simp [h]
  right_inv x := by cases h : c x.2 <;> simp [h]

theorem read_old (g : Perm (Fin m)) (x : Fin m) : old g (0,x) = (0,g x) := by
  simp [old,layers]

theorem read_bit (c : Fin m → Bool) (x : Fin m) : (bit c (0,x)).1 = 1 ↔ c x = true := by
  cases h : c x <;> simp [bit,h]

def encode (p : Perm (Cells 3 m)) (u : Input r m k) : Y r m k :=
  (label p (turn 3 m), label p (mark m), fun i => label p (old (u.1 i)),
    fun j => label p (bit fun x => u.2 x j))

def rename (σ : Perm (Fin m)) (u : Input r m k) : Input r m k :=
  (conjugate σ u.1, fun x => u.2 (σ.symm x))

theorem exact_colours (S : Finset (Input r m k))
    (hs : ∀ σ u, u ∈ S → rename σ u ∈ S) :
    (output encode S).card * m.factorial = (3*m).factorial * S.card := by
  apply exact_output encode S (fun y => scan y.1 (fun x => y.2.1 x = x))
  · intro p w
    apply scan_eq
    intro x
    simp only [encode,at_point,Equiv.apply_eq_iff_eq,first]
  · intro p u v h
    apply Prod.ext
    · funext i
      apply Perm.ext
      intro x
      have e := cancel p (congrArg (fun a : Y r m k => a.2.2.1 i) h)
      have t := DFunLike.congr_fun e (0,x)
      simp only [read_old,Prod.mk.injEq,true_and] at t
      exact t
    funext x j
    have e := cancel p (congrArg (fun a : Y r m k => a.2.2.2 j) h)
    apply Bool.eq_iff_iff.mpr
    rw [← read_bit (fun y => u.2 y j) x,← read_bit (fun y => v.2 y j) x,e]
  intro p σ u hu
  refine ⟨_,hs σ u hu,Prod.ext (turn_change p σ) (Prod.ext (Frames.change p σ ?_)
    (Prod.ext ?_ ?_))⟩
  · intro i x; rfl
  · funext i
    apply Frames.change
    intro j x
    by_cases h : j = 0 <;> simp [old,layers,h,rename,conjugate]
  funext j
  apply Frames.change
  intro i x
  simp [bit,rename]

theorem with_remainder (S : Finset (Input r m k)) (hs : ∀ σ u, u ∈ S → rename σ u ∈ S)
    (l : ℕ) :
    (3*m+l).choose l * (output encode S).card * m.factorial * l.factorial =
      (3*m+l).factorial * S.card := by
  rw [mul_assoc _ (output encode S).card,exact_colours S hs,
    ← Nat.add_choose_mul_factorial_mul_factorial (3*m) l]
  ring

end Colour
end IsingGraphCovers
