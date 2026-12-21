module
public import IsingGraphCovers.Paper01.ConnectedRate
public import IsingGraphCovers.Paper01.KinkBound

/-! Conversion between the connected indicator moment and the type diagonal.
An arbitrarily small leading error suffices even when the second term is unknown. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

private theorem extend_bound (f : ℕ → ℝ) {ε : ℝ} (he : 0 < ε)
    (small : ∀ᶠ n in atTop, f n ≤ exp (ε*n*log n)) :
    ∃ C ≥ (0:ℝ), ∀ n : ℕ, 1 ≤ n → f n ≤ exp ((ε*log n+C)*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp small
  let C := ∑ i ∈ Finset.range N, |f i|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun n hn => ?_⟩
  by_cases h : N ≤ n
  · exact (hN n h).trans (exp_le_exp.mpr (by linarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)]))
  have hm : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have a : f n ≤ C := (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
  apply a.trans
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left hm hc,mul_nonneg (mul_nonneg he.le (log_nonneg hm))
    (Nat.cast_nonneg (α := ℝ) n)]

variable (T : RootedTree G) (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB)
include hc

theorem zero_diagonal {s : ℝ} (hs : 0 ≤ s) (h0 : Flat (connectedRate G J h pB s)) :
    (table T hr H).ZeroRate s := by
  intro ε he
  apply extend_bound (fun n => (table T hr H).B s n n) he
  filter_upwards [eventually_gt_atTop 1,h0 _ he] with n hn hε
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hq := mul_nonneg hs (log_pos hp).le
  have low := indicator_lower hc hr H (by omega : 0 < n) hq
  have pos := lt_of_lt_of_le (by positivity) low
  rw [connected_identity T hc hr H]
  have hsc : scale G n n ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (table T hr H).pos.le (factorial_gap n).2)
  apply (mul_le_of_le_one_right pos.le hsc).trans
  rw [← log_le_iff_le_exp pos,mul_assoc]
  exact (div_le_iff₀ (mul_pos (by linarith) (log_pos hp))).mp hε

theorem positive_diagonal {s : ℝ} (hs : 0 ≤ s) (h0 : ¬ Flat (connectedRate G J h pB s)) :
    ∃ ε > (0:ℝ), ∃ᶠ n : ℕ in atTop, exp (ε*n*log n) ≤ (table T hr H).B s n n := by
  unfold Flat at h0
  push Not at h0
  obtain ⟨ε,he,fr⟩ := h0
  have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let b := (G.cycleRank:ℝ)-1
  have hb : 0 ≤ b := (table T hr H).pos.le
  refine ⟨ε/2,half_pos he,?_⟩
  apply Frequently.mono (fr.and_eventually ((eventually_gt_atTop 1).and
    ((L.const_mul_atTop (half_pos he)).eventually (eventually_ge_atTop b))))
  rintro n ⟨a,hn,lg⟩
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hq := mul_nonneg hs (log_pos hp).le
  have low := indicator_lower hc hr H (by omega : 0 < n) hq
  have pos := lt_of_lt_of_le (by positivity) low
  change b ≤ ε/2 * log n at lg
  rw [connectedRate,lt_div_iff₀ (mul_pos hn' (log_pos hp))] at a
  rw [connected_identity T hc hr H,scale,← le_log_iff_exp_le (mul_pos pos (exp_pos _)),
    log_mul pos.ne' (exp_pos _).ne', log_exp]
  unfold b at *
  linarith [mul_le_mul_of_nonneg_left (factorial_gap n).1 hb,
    mul_le_mul_of_nonneg_right lg hn'.le]

theorem boundary {s t : ℝ} (hs : 0 < s) (hs0 : Flat (connectedRate G J h pB s))
    (ht : 0 ≤ t) (ht0 : ¬ Flat (connectedRate G J h pB t)) :
    (table T hr H).Boundary (sigma G J h pB) ∧ s ≤ sigma G J h pB ∧ sigma G J h pB ≤ t := by
  let A := {u | 0 ≤ u ∧ limsup (connectedRate G J h pB u) atTop = 0}
  have mem : s ∈ A := ⟨hs.le,(connected_flat hc hr H hs.le).mpr hs0⟩
  have up : t ∈ upperBounds A := by
    rintro u ⟨hu,hu0⟩
    exact le_of_not_gt (fun h => ht0 (mono_flat hc hr H ht h.le
      ((connected_flat hc hr H hu).mp hu0)))
  have bd : BddAbove A := ⟨t,up⟩
  have lo : s ≤ sSup A := le_csSup bd mem
  refine ⟨⟨hs.trans_le lo,?_,?_⟩,lo,csSup_le ⟨s,mem⟩ up⟩
  · intro u hu
    obtain ⟨v,⟨hv,hv0⟩,huv⟩ := exists_lt_of_lt_csSup (s := A) ⟨s,mem⟩ hu.2
    exact zero_diagonal T hc hr H hu.1.le (mono_flat hc hr H hu.1.le huv.le
      ((connected_flat hc hr H hv).mp hv0))
  intro u hu
  have hp := (hs.trans_le lo).trans hu
  exact positive_diagonal T hc hr H hp.le (fun f =>
    hu.not_ge (le_csSup bd (show u ∈ A from ⟨hp.le,(connected_flat hc hr H hp.le).mpr f⟩)))

end IsingGraphCovers.Orbits
