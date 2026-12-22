module
public import IsingGraphCovers.Paper02.SurfaceWindow

/-! Part II, Proposition 3.26. Reduce (3.14) on two nested sets of
maximizers to the two-logarithm formula. At weight x on U, the
pressure is p + ax, with a the gain difference and p the lower pressure. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Nested

/-- Probability that coordinate i is absent from the chosen subset. -/
def absent (L U : Finset ι) (x : ℝ) (i : ι) : ℝ :=
  (if i ∈ L then 0 else 1-x) + (if i ∈ U then 0 else x)

def entropy (L U : Finset ι) (x : ℝ) :=
  -(x*log x) - (1-x)*log (1-x) +
    ∑ i : ι, (1 - absent L U x i + absent L U x i * log (absent L U x i))

theorem reduce {L U : Finset ι} (h : L ⊆ U) :
    entropy L U = score L.card (U \ L).card 1 ((U \ L).card - (1:ℝ)) := by
  funext x
  have term (i : ι) : 1 - absent L U x i + absent L U x i * log (absent L U x i) =
      (if i ∈ L then (1:ℝ) else 0) +
      (if i ∈ U \ L then x + (1-x)*log (1-x) else 0) := by
    by_cases hi : i ∈ L
    · simp [absent,hi,h hi]
    by_cases hu : i ∈ U <;> simp [absent,hi,hu]
  simp only [entropy, term, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,score]
  ring

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {q₀ : ℕ → ℝ} {p a : ℝ} {L U : Finset ι}

theorem continuous_response (h : L ⊆ U) (hd : (U \ L).card = 1)
    (H : Formula B q₀ p a (entropy L U)) (hb : BoundedPressure B)
    (v : ℝ) {q : ℕ → ℝ} (hq : Tendsto (fun n => q n - (q₀ n + v)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (B n).eventMass (q n) ((B n).region {z | ε ≤ |z-(p+a*min 1 (exp (v*a)))|}) ≤
        exp (size n * (-δ)) := by
  rw [reduce h,hd,Nat.cast_one,sub_self] at H
  simpa only [div_one, add_sub_cancel_left] using H.one_log hb one_pos v hq he

theorem coexistence (h : L ⊆ U) (hd : 2 ≤ (U \ L).card)
    (H : Formula B q₀ p a (entropy L U)) (hb : BoundedPressure B) (ha : 0 < a) :
    let d : ℝ := (U \ L).card
    ∃ x ∈ Ioo (0:ℝ) (1/d), log x = d*(x-1) ∧
      CoexistenceWindow B (fun n => q₀ n + (log x+(d-1)*log (1-x))/a)
        (p+a*x) (p+a) := by
  rw [reduce h] at H
  exact H.nested hb ha (by exact_mod_cast (show 1 < (U \ L).card by omega))

end Nested
end IsingGraphCovers.Ensemble
