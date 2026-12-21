module
public import IsingGraphCovers.Paper01.PressureLDP
public import IsingGraphCovers.Paper01.Localization

/-! Specialization to finite Ising graphs. The input is a logarithmic
estimate on ordinary cardinalities of sets of labelled wirings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Ensemble Real Filter Set
open scoped Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

def excess := log (G.Z J h) - pB

def normalized (n : ℕ) (w : Wiring E (n+1)) :=
  (log (G.coverZ J h w) / size n - pB) / G.excess J h pB

/-- An integer count divided by (M!)^|E|. -/
def wiringFraction (n : ℕ) (x : ℝ) : ℝ :=
  ((Count.band (G.normalized J h pB) n x).card : ℝ) /
    (((n+1).factorial : ℝ) ^ Fintype.card E)

/-- The pressure bounds and A(a) only. Positivity of the fraction on
the counted windows is explicit since Lean assigns a value to log 0. -/
structure WiringLaw : Prop where
  pos : 0 < G.excess J h pB
  support : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1
  count : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
    0 < G.wiringFraction J h pB n x ∧
    |log (G.wiringFraction J h pB n x) -
      size n * (Rate.rate G.cycleRank 0 x - G.cycleRank * log (size n) * x)| ≤ size n * ε

theorem fraction_eq (n : ℕ) (x : ℝ) :
    (G.allCovers J h (n+1)).eventMass 0 (Count.band (G.normalized J h pB) n x) =
      G.wiringFraction J h pB n x := by
  simp only [eventMass,prob_zero,Finset.sum_const,nsmul_eq_mul,Wiring.count,wiringFraction]
  push_cast
  rw [mul_one_div]

variable {G J h pB}

theorem WiringLaw.toCount (H : G.WiringLaw J h pB) :
    Count (fun n => G.allCovers J h (n+1)) G.cycleRank (G.excess J h pB) pB
      (G.normalized J h pB) := by
  refine ⟨H.pos,H.support,?_,?_⟩
  · intro n w
    rw [normalized,mul_div_cancel₀ _ H.pos.ne',add_sub_cancel]
    rfl
  intro ε he
  filter_upwards [H.count ε he] with n hn x hx
  obtain ⟨hp,hb⟩ := hn x hx
  change exp _ ≤ (G.allCovers J h (n+1)).eventMass 0 (Count.band (G.normalized J h pB) n x) ∧
    (G.allCovers J h (n+1)).eventMass 0 (Count.band (G.normalized J h pB) n x) ≤ exp _
  rw [G.fraction_eq,← le_log_iff_exp_le hp,← log_le_iff_le_exp hp]
  unfold baseScore
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

/-- For r ≥ 2, the closest-zero constant for the Ising spin sum follows
from the pressure bounds and the uniform count at zero tilt. -/
theorem WiringLaw.nearest (H : G.WiringLaw J h pB) (hr : 2 ≤ G.cycleRank) :
    ∃ x ∈ Ioo (0:ℝ) (1/G.cycleRank), log x = G.cycleRank * (x-1) ∧
      (∀ᶠ n in atTop, (G.allCovers J h (n+1)).heights.Nonempty) ∧
      Tendsto (fun n => size n * sInf (G.allCovers J h (n+1)).heights)
        atTop (𝓝 (π / ((log (G.Z J h)-pB)*(1-x)))) := by
  have hr' : (2:ℝ) ≤ G.cycleRank := by exact_mod_cast hr
  obtain ⟨x,⟨hx,he⟩,_⟩ := Phase.coexistence_root (show (1:ℝ) < G.cycleRank by linarith)
  exact ⟨x,hx,he,H.toCount.nearest hr' hx he⟩

end IsingGraphCovers.Graph
