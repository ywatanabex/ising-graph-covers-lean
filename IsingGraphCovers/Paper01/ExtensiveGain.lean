module
public import IsingGraphCovers.Paper01.EdgeGas

/-! An explicit connected lift with extensive gain gives a finite upper bound on σ. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

open Finset Bethe CycleLift

theorem cycle_lift (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (lo : ∀ e, 0 < tanh (J e)) :
    ∃ c > (0:ℝ), ∀ m : ℕ, 1 ≤ m → ∃ w : Wiring E m, (G.lift w).support.Connected ∧
      m*c ≤ G.gain J 0 (zeroFieldTree G J) w := by
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Chord T) by rw [chords T hc]; omega)
  obtain ⟨A,ha,ne,even⟩ := even_exists G hc.nonempty (univ.erase a.val)
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; have := ample hc hr; omega)
  refine ⟨log (1 + weight J A),log_pos (lt_add_of_pos_right _ (weight_pos lo A)),fun m hm => ?_⟩
  let u : Wiring (Chord T) m := fun b => if b.val = a.val then finRotate m else 1
  have tr : Single u := by
    refine ⟨hm,fun P hp => (cyclic_single hm).2 P ?_⟩
    intro _ i
    simpa [cyclic,u] using hp a i
  refine ⟨liftTuple T u,(connected_tuple ..).mpr tr,weight_copies lo _ ne even ?_⟩
  intro e he
  have hne := (mem_erase.mp (ha he)).1
  by_cases h : T.IsTreeEdge e <;> simp [liftTuple,RootedTree.alignedEquiv,h,u,hne]

theorem extensive {c : ℝ} (hc : 0 < c)
    (H : ∀ m : ℕ, 1 ≤ m → ∃ w : Wiring E m, (G.lift w).support.Connected ∧
      m*c ≤ G.gain J h pB w) :
    ∃ t ≥ (0:ℝ), ¬ Flat (connectedRate G J h pB t) := by
  let t := ((Fintype.card E:ℝ)+1)/c
  have ht : 0 < t := by unfold t; positivity
  have tc : t*c = (Fintype.card E:ℝ)+1 := div_mul_cancel₀ _ hc.ne'
  refine ⟨t,ht.le,fun small => ?_⟩
  obtain ⟨m,h1,up⟩ := ((eventually_gt_atTop (1:ℕ)).and
    (small (1/2) (by norm_num))).exists
  obtain ⟨w,hw,hw'⟩ := H m h1.le
  have hm : 1 < (m:ℝ) := by exact_mod_cast h1
  have h0 : 0 < (m:ℝ) := by linarith
  have hl := log_pos hm
  have hm' := mul_pos h0 hl
  have lower : exp (m*log m) ≤ indicatorMoment J h pB G m (t*log m) := by
    rw [indicatorMoment,mean,le_div_iff₀ (denom_pos ..)]
    apply le_trans _ (single_le_sum _ (mem_univ w))
    · rw [ite_eq_left hw,denom,← log_le_log_iff (by positivity) (exp_pos _),
        log_mul (exp_pos _).ne' (by positivity),log_exp,log_exp,log_pow]
      unfold Graph.gain at hw'
      linarith [mul_le_mul_of_nonneg_left hw' (mul_pos ht hl).le,
        mul_le_mul_of_nonneg_left (factorial_gap m).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card E)),
        congrArg (fun x => x * (m:ℝ) * log m) tc]
    intro v _
    split <;> positivity
  have a := log_le_log (exp_pos _) lower
  rw [log_exp] at a
  rw [connectedRate,div_le_iff₀ hm'] at up
  linarith

end IsingGraphCovers.Orbits
