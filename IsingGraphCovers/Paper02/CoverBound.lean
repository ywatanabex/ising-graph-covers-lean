module
public import IsingGraphCovers.Paper02.TwoPeaks

/-! The boundedness assumption of the two-point lemma is automatic
for every family of Ising covers with fixed real parameters. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Ensemble
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Graph V E) (J : E → ℝ) (h : V → ℝ)

def energyBudget : ℝ := (∑ e, |J e|) + ∑ v, |h v|

private theorem log_bound :
    |log (G.Z J h)| ≤ Fintype.card V * log 2 + energyBudget J h := by
  classical
  have spin (b : Bool) : |IsingGraphCovers.sign b| = 1 := by
    cases b <;> simp [IsingGraphCovers.sign]
  have H (s : Spin V) :
      |G.interaction J s + ∑ v, h v * IsingGraphCovers.sign (s v)| ≤ energyBudget J h := by
    unfold interaction energyBudget
    apply (abs_add_le ..).trans
    apply add_le_add
    · apply (Finset.abs_sum_le_sum_abs ..).trans
      simp only [abs_mul, spin, mul_one, le_refl]
    · apply (Finset.abs_sum_le_sum_abs ..).trans
      simp only [abs_mul, spin, mul_one, le_refl]
  have eq (a : ℝ) : (∑ _ : Spin V, exp a) = exp (Fintype.card V * log 2 + a) := by
    rw [exp_add, exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
    simp [Spin]
  have hlow : exp (Fintype.card V * log 2 + -energyBudget J h) ≤ G.Z J h := by
    rw [← eq]
    exact Finset.sum_le_sum fun s _ => exp_le_exp.mpr (abs_le.mp (H s)).1
  have hupp : G.Z J h ≤ exp (Fintype.card V * log 2 + energyBudget J h) := by
    rw [← eq]
    exact Finset.sum_le_sum fun s _ => exp_le_exp.mpr (abs_le.mp (H s)).2
  apply abs_le.mpr
  refine ⟨?_,(log_le_iff_le_exp (G.Z_pos J h)).mpr hupp⟩
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith [(le_log_iff_exp_le (G.Z_pos J h)).mpr hlow]

theorem pressure_abs {m : ℕ} [NeZero m] (w : Wiring E m) :
    |(G.allCovers J h m).pressure w| ≤ Fintype.card V * log 2 + energyBudget J h := by
  change |log (G.coverZ J h w) / (m : ℝ)| ≤ _
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))]
  refine ((G.lift w).log_bound (fun e => J e.1) (fun v => h v.1)).trans ?_
  simp [energyBudget, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.mul_sum]
  linarith

theorem covers_bounded : BoundedPressure (fun n => G.allCovers J h (n+1)) := by
  let C := (Fintype.card V : ℝ)*log 2 + energyBudget J h
  exact ⟨|C|+1,by positivity,fun _ w => (G.pressure_abs J h w).trans
    ((le_abs_self C).trans (by linarith))⟩

theorem connected_bounded : BoundedPressure (fun n => G.connectedCovers J h (n+1)) := by
  obtain ⟨C,hC,hb⟩ := G.covers_bounded J h
  exact ⟨C,hC,fun n w => hb n w.val⟩

end IsingGraphCovers.Graph
