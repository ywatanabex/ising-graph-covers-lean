module

public import IsingGraphCovers.Paper07.Eulerian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Paper VII: log coordinates, with no factors of 1/2. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Finset Real

variable {V E : Type} (G : Graph V E)

def tail (d : Dart E) := head G (rev d)

@[simp] theorem rev_rev (d : Dart E) : rev (rev d) = d := by
  rcases d with ⟨e,s⟩; simp [rev]

@[simp] theorem rev_edge (d : Dart E) : (rev d).1 = d.1 := rfl

@[simp] theorem tail_rev (d : Dart E) : tail G (rev d) = head G d := by simp [tail]

def gain (a : ℝ) : ℝ := |a-1| / (a+1)

def update (a x : ℝ) : ℝ := log ((a * exp x + 1) / (exp x + a))

variable [Fintype E] [DecidableEq V]

def incoming (v : V) : Finset (Dart E) := univ.filter (fun d => head G d = v)

def edgeWeight (t : E → ℝ) (p : V → ℝ) (d : Dart E) : ℝ :=
  (t d.1 * p (tail G d) + (t d.1)^2 * p (head G d)) / (1-(t d.1)^2)

/-- A positive strict supersolution of the comparison matrix in (W). -/
def Weak (t : E → ℝ) : Prop :=
  ∃ p : V → ℝ, (∀ v, 0 < p v) ∧ ∀ v, ∑ d ∈ incoming G v, edgeWeight G t p d < p v

variable [DecidableEq E]

def degreeIn (S : Finset E) (v : V) :=
  ((incoming G v).filter fun d => d.1 ∈ S).card

def signed (S : Finset E) (d : Dart E) (x : ℝ) := if d.1 ∈ S then -x else x

def fieldLog (b : V → ℝ) (S : Finset E) (x : Dart E → ℝ) (v : V) :=
  (log (b v) + ∑ d ∈ incoming G v, signed S d (x d)) / (1-(degreeIn G S v : ℝ))

def step (a : E → ℝ) (b : V → ℝ) (S : Finset E) (x : Dart E → ℝ) (d : Dart E) :=
  update (a d.1) (fieldLog G b S x (tail G d) - x (rev d))

end IsingGraphCovers.PaperVII
