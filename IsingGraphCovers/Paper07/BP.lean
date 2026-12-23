module

public import IsingGraphCovers.Common.Graph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real BP in ratio coordinates. Parameters a and b stand for exp(2J)
and exp(2h) of the *measurement* model. No genericity convention. -/
@[expose] public noncomputable section
namespace IsingGraphCovers
namespace BP

abbrev Dart (E : Type) := E × Bool
def rev {E : Type} (d : Dart E) : Dart E := (d.1, !d.2)
variable {V E : Type} (G : Graph V E)

def head (d : Dart E) := if d.2 then G.src d.1 else G.dst d.1

variable [Fintype E] [DecidableEq E] [DecidableEq V]

def cavity (b : V → ℝ) (y : Dart E → ℝ) (d : Dart E) :=
  b (head G (rev d)) * ∏ u ∈ Finset.univ.filter
    (fun u => head G u = head G (rev d) ∧ u ≠ rev d), y u

def totalField (b : V → ℝ) (y : Dart E → ℝ) (v : V) :=
  b v * ∏ u ∈ Finset.univ.filter (fun u => head G u = v), y u

/-- Exclude zero coordinates, poles and unnormalizable beliefs. -/
structure Admissible (a : E → ℝ) (b : V → ℝ) (y : Dart E → ℝ) : Prop where
  nonzero : ∀ d, y d ≠ 0
  denom : ∀ d, cavity G b y d + a d.1 ≠ 0
  normal : ∀ v, 1 + totalField G b y v ≠ 0
  fixed : ∀ d, y d * (cavity G b y d + a d.1) = a d.1 * cavity G b y d + 1

abbrev RealRoot (a : E → ℝ) (b : V → ℝ) := { y // Admissible G a b y }
abbrev PositiveRoot (a : E → ℝ) (b : V → ℝ) :=
  { y // Admissible G a b y ∧ ∀ d, 0 < y d }

theorem rational_fixed {a : E → ℝ} {b : V → ℝ} {y : Dart E → ℝ}
    (hy : Admissible G a b y) (d : Dart E) :
    y d = (a d.1 * cavity G b y d + 1) / (cavity G b y d + a d.1) :=
  (eq_div_iff (hy.denom d)).mpr (hy.fixed d)

/-- Convert the cycle-rank count on a lift into the base-two rate per sheet. -/
theorem real_rate_of_count [Fintype V] {M : ℕ} [NeZero M]
    (w : Wiring E M) (h : Fintype.card V ≤ Fintype.card E)
    (a : E × Fin M → ℝ) (b : V × Fin M → ℝ)
    (sectors : Nat.card (RealRoot (G.lift w) a b) = 2 ^ (G.lift w).cycleRank) :
    Real.log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / Real.log 2 / M =
      ((Fintype.card E - Fintype.card V : ℕ) : ℝ) + ((G.lift w).components : ℝ) / M := by
  rw [sectors, G.cycleRank_lift h, Nat.cast_pow, Real.log_pow]
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  push_cast
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

end BP
end IsingGraphCovers
