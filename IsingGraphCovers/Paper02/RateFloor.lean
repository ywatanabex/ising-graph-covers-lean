module
public import IsingGraphCovers.Paper02.CapacityRate

/-! Two elementary lower bounds at speed m log m. A transitive wiring
contributes its whole orbit. For the unrestricted law use the identity tuple. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set Faces Residual
open scoped Topology Classical
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {m : ℕ} {J : E → ℝ} {h : V → ℝ} {pB a t : ℝ}

theorem connected_line (T : RootedTree G) (hc : G.support.Connected) (hr : G.cycleRank = 2)
    (hm : 1 < m) (ht : 0 ≤ t) (u : Wiring (Chord T) m) (hs : Single u)
    (gain : m*a ≤ excessSum T J h pB m u) :
    t*a-1-1/m ≤ connectedRate G J h pB t m := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hl := log_pos h1
  have hq := mul_nonneg ht hl.le
  let A := orbit u
  have sub : A ⊆ transitive (Chord T) m := by
    intro v hv
    obtain ⟨g,rfl⟩ := mem_orbit.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,renamed_single hs _⟩
  let q := t*log m
  let f := fun w => exp (q * excessSum T J h pB m w)
  have same (v) (hv : v ∈ A) : f v = f u := by
    obtain ⟨g,rfl⟩ := mem_orbit.mp hv
    unfold f excessSum
    rw [rename_lift,Graph.coverZ_relabel]
  have bound : (A.card:ℝ)*f u / ((m.factorial:ℝ)^2) ≤ indicatorMoment J h pB G m q := by
    rw [indicator_aligned T,mean,denom,chords T hc,hr]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_congr rfl same]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)
  have fac : (m.factorial:ℝ) ≤ (A.card:ℝ) * m := by
    exact_mod_cast (show m.factorial ≤ A.card * m from
      (orbit_card u).symm.le.trans (Nat.mul_le_mul_left _ (deck_bound hs)))
  have hpos : (0:ℝ) < m.factorial := by positivity
  have hA : (0:ℝ) < A.card := pos_of_mul_pos_left (hpos.trans_le fac) hp.le
  have fe := log_le_log hpos fac
  rw [log_mul hA.ne' hp.ne'] at fe
  have lb := log_le_log (show 0 < (A.card:ℝ)*f u / ((m.factorial:ℝ)^2) from
    div_pos (mul_pos hA (exp_pos _)) (by positivity)) bound
  rw [log_div (by unfold f; positivity) (by positivity),log_mul hA.ne' (exp_pos _).ne',
    log_pow, Nat.cast_ofNat] at lb
  unfold q at lb
  rw [log_exp] at lb
  rw [connectedRate,le_div_iff₀ (mul_pos hp hl),sub_mul,← mul_assoc (1/(m:ℝ)),one_div,
    inv_mul_cancel₀ hp.ne']
  linarith [mul_le_mul_of_nonneg_left gain hq,(factorial_gap m).2]

theorem identity_line (T : RootedTree G) (hc : G.support.Connected) (hm : 1 < m)
    (J : E → ℝ) (h : V → ℝ) (pB t : ℝ) :
    t * G.excess J h pB - G.cycleRank ≤ G.leading J h pB t m := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  let S : Finset (Fin m) := Finset.univ
  let e : Fin 0 ≃ {i // i ∉ S} := (Fintype.equivFinOfCardEq (by simp [S])).symm
  let u := extend e (fun _ : Chord T => (1 : Equiv.Perm (Fin 0)))
  have ez : G.coverZ J h (liftTuple T u) = (G.Z J h)^m := by
    unfold u
    rw [lift_extend,split_Z,empty_Z]
    simp [S]
  rw [Graph.leading,le_div_iff₀ (mul_pos hp (log_pos h1)),← exp_le_exp,
    Graph.logMoment,exp_centered,align_mean J h T (fun z => exp (t*log m * (log z - m*pB))),
    mean,denom,chords T hc,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (exp_pos _).le) (Finset.mem_univ u))
  rw [ez,log_pow,← log_le_log_iff (by positivity) (exp_pos _),log_exp,
    log_mul (exp_pos _).ne' (by positivity),log_pow,log_exp,Graph.excess]
  linarith [mul_le_mul_of_nonneg_left (factorial_gap m).2
    (Nat.cast_nonneg (α := ℝ) G.cycleRank)]
end IsingGraphCovers.Orbits
