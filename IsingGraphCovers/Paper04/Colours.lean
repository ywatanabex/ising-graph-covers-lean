module
public import IsingGraphCovers.Paper04.Envelope
public import IsingGraphCovers.Paper04.Macro

/-! The six missing-edge colours in the connected ensemble. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

def L (z : ℝ) := z * log z

def colourScore (c x : ℝ) (z : E → ℝ) :=
  (2+c)*x - 4*L (1-x) + ∑ i, (L (1-x+z i) - L (z i))

private theorem tangent {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hw : 0 ≤ w) :
    L (u+w) - L w ≤ (u+w)*log (u+v) - w*log v := by
  unfold L
  rcases hu.eq_or_lt with h|h
  · subst u; simp
  rcases hw.eq_or_lt with z|z
  · subst w; simpa using mul_le_mul_of_nonneg_left (log_le_log h (show u ≤ u+v by linarith)) h.le
  have a : 0 < u+w := by positivity
  have b : 0 < u+v := by positivity
  have t := (le_div_iff₀ b).mp (le_sub_iff_add_le.mp (log_le_sub_one_of_pos (div_pos a b)))
  have r := (le_div_iff₀ (mul_pos b z)).mp (le_sub_iff_add_le.mp
    (log_le_sub_one_of_pos (div_pos (mul_pos a hv) (mul_pos b z))))
  rw [log_div a.ne' b.ne'] at t
  rw [log_div (by positivity) (by positivity),log_mul a.ne' hv.ne',log_mul b.ne' z.ne'] at r
  apply le_of_mul_le_mul_right _ b
  linear_combination u*t+r

theorem constant (c x : ℝ) :
    colourScore c x (fun _ => x/6) = score c x := by
  simp only [colourScore,Finset.sum_const,Finset.card_univ,Fintype.card_fin,E,
    nsmul_eq_mul,Nat.cast_ofNat,L,score,show 1-x+x/6 = 1-5*x/6 by ring]
  ring

theorem balanced {c x : ℝ} {z : E → ℝ} (hx : x ≤ 1) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i = x) : colourScore c x z ≤ score c x := by
  have hn : 0 ≤ x := hs ▸ Finset.sum_nonneg fun i _ => hz i
  rcases hn.eq_or_lt with h|h
  · have he : z = fun _ => x/6 := by
      funext i
      have := Finset.single_le_sum (f := z) (fun j _ => hz j) (Finset.mem_univ i)
      rw [hs] at this
      linarith [hz i]
    rw [he,constant]
  apply le_trans (add_le_add (le_refl _) (Finset.sum_le_sum fun i _ =>
    tangent (sub_nonneg.mpr hx) (show 0 < x/6 by positivity) (hz i)))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_add_distrib,hs,
    Finset.sum_const,Finset.card_univ,show Fintype.card E = 6 from Fintype.card_fin _,nsmul_eq_mul]
  simp only [Nat.cast_ofNat,L,score,show 1-x+x/6 = 1-5*x/6 by ring]
  exact le_of_eq (by ring)

end IsingGraphCovers.Tetrahedron.Diamond
