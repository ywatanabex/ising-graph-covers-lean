module
public import IsingGraphCovers.Common.Ising

/-! A single switch only changes two edge interactions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Finset
variable {V E : Type} {M : ℕ} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (J : E → ℝ) (w : Wiring E M) (e : E) (i j : Fin M)

omit [Fintype V] in
theorem switch_interaction (s : Spin (V × Fin M)) :
    (G.lift (Wiring.switch w e i j)).interaction (fun a => J a.1) s ≤
    (G.lift w).interaction (fun a => J a.1) s + 4 * |J e| := by
  let bound (p : E × Fin M) (k : Fin M) := if p = (e,k) then 2 * |J e| else 0
  have total : (∑ p, (bound p i + bound p j)) = 4 * |J e| := by
    simp [sum_add_distrib, bound]
    ring
  rw [← total, interaction, interaction, ← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨a,k⟩ _
  by_cases ha : a = e
  · subst a
    by_cases hk : k = i ∨ k = j
    · have cost (x y z : Bool) :
          J e * sign x * sign y ≤ J e * sign x * sign z + 2 * |J e| := by
        cases x <;> cases y <;> cases z <;> simp [sign] <;>
          linarith [le_abs_self (J e), neg_le_abs (J e)]
      refine le_trans (cost _ _ _) (add_le_add le_rfl ?_)
      rcases hk with rfl | rfl <;> simp [bound] <;> split <;> positivity
    · push Not at hk
      simp [bound, lift, Wiring.switch, Equiv.swap_apply_def, hk.1, hk.2]
  · simp [bound, lift, Wiring.switch, ha]

variable [DecidableEq V]

theorem switch_Z (h : V → ℝ) :
    G.coverZ J h (Wiring.switch w e i j) ≤ G.coverZ J h w * exp (4 * |J e|) := by
  unfold coverZ Z
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rw [← exp_add, exp_le_exp]
  exact (add_le_add_left (G.switch_interaction J w e i j s) _).trans_eq (add_right_comm _ _ _)

theorem switch_logZ (h : V → ℝ) :
    |log (G.coverZ J h (Wiring.switch w e i j)) - log (G.coverZ J h w)| ≤ 4 * |J e| := by
  have one (u : Wiring E M) :
      log (G.coverZ J h (Wiring.switch u e i j)) ≤ log (G.coverZ J h u) + 4 * |J e| := by
    have hh := log_le_log (G.coverZ_pos J h _) (G.switch_Z J u e i j h)
    rwa [log_mul (G.coverZ_pos J h u).ne' (exp_pos _).ne', log_exp] at hh
  have rev := one (Wiring.switch w e i j)
  rw [Wiring.switch_twice] at rev
  exact abs_sub_le_iff.mpr ⟨by linarith [one w], by linarith⟩

end IsingGraphCovers.Graph
