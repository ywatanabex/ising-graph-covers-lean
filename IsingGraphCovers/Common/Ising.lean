module

public import IsingGraphCovers.Common.Graph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! True partition sums, sheet labelling and staggered fields. -/
@[expose] public noncomputable section
namespace IsingGraphCovers
open Real

abbrev Spin (V : Type) := V → Bool
def sign (s : Bool) : ℝ := if s then 1 else -1

variable {V E : Type} {M : ℕ}

def onSheets {A : Type} (g : A → Equiv.Perm (Fin M)) : Equiv.Perm (A × Fin M) where
  toFun a := (a.1, g a.1 a.2)
  invFun a := (a.1, (g a.1).symm a.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def pullSpin (f : Equiv.Perm V) : Equiv.Perm (Spin V) where
  toFun s := s ∘ f
  invFun s := s ∘ f.symm
  left_inv := by intro s; ext v; simp
  right_inv := by intro s; ext v; simp

namespace Graph
variable (G : Graph V E) [Fintype V] [Fintype E]

def interaction (J : E → ℝ) (s : Spin V) :=
  ∑ e, J e * sign (s (G.src e)) * sign (s (G.dst e))

variable [DecidableEq V]

def Z (J : E → ℝ) (h : V → ℝ) : ℝ :=
  ∑ s : Spin V, exp (G.interaction J s + ∑ v, h v * sign (s v))

theorem Z_pos (J : E → ℝ) (h : V → ℝ) : 0 < G.Z J h := by
  classical
  unfold Z
  exact Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

def coverZ (J : E → ℝ) (h : V → ℝ) (w : Wiring E M) : ℝ :=
  (G.lift w).Z (fun a => J a.1) (fun a => h a.1)

theorem coverZ_pos (J : E → ℝ) (h : V → ℝ) (w : Wiring E M) :
    0 < G.coverZ J h w := (G.lift w).Z_pos _ _

theorem coverZ_relabel (J : E → ℝ) (h : V → ℝ) (w : Wiring E M)
    (g : V → Equiv.Perm (Fin M)) : G.coverZ J h (G.relabel w g) = G.coverZ J h w := by
  classical
  unfold coverZ Z interaction
  apply Fintype.sum_equiv (pullSpin (onSheets g))
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · symm
    apply Fintype.sum_equiv (onSheets fun e => g (G.src e))
    rintro ⟨e,i⟩
    simp [pullSpin, onSheets, lift]
  · symm
    apply Fintype.sum_equiv (onSheets g)
    intro a
    rfl

def flip (c : V → Bool) : Equiv.Perm (Spin V) where
  toFun s v := if c v then !(s v) else s v
  invFun s v := if c v then !(s v) else s v
  left_inv := by intro s; ext v; dsimp; cases c v <;> simp
  right_inv := by intro s; ext v; dsimp; cases c v <;> simp

omit [Fintype V] [DecidableEq V] in
theorem sign_flip (c : V → Bool) (s : Spin V) (v : V) :
    sign (flip c s v) = (if c v then -1 else 1) * sign (s v) := by
  by_cases hc : c v = true <;> by_cases hs : s v = true <;> simp [sign, flip, hc, hs]

/-- Alternating-field identity, for any site field and either sign of J. -/
theorem bipartite_gauge (J : E → ℝ) (h : V → ℝ) (c : V → Bool)
    (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) :
    G.Z (fun e => -J e) h = G.Z J (fun v => (if c v then -1 else 1) * h v) := by
  classical
  unfold Z interaction
  apply Fintype.sum_equiv (flip c)
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro e _
    rw [sign_flip, sign_flip]
    have he := hc e
    cases h₁ : c (G.src e) <;> cases h₂ : c (G.dst e) <;>
      simp [h₁, h₂] at he ⊢
  · apply Finset.sum_congr rfl
    intro v _
    rw [sign_flip]
    by_cases hcv : c v = true <;> simp [hcv]

end Graph
end IsingGraphCovers
