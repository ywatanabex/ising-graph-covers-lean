module
public import IsingGraphCovers.Paper01.CircuitTail

/-! High-temperature (R) at zero field from combinatorial data alone.
The pressure used here is the explicit tree value. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set
open scoped Topology Classical

open Hidden Circuit
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E)

/-- A lifted formulation of balance and propagation at girth g. Only
combinatorial data are required. In particular the hypotheses involve
neither the coupling nor a bound on the partition function. -/
def CycleBalance (g : ℕ) : Prop :=
  1 ≤ g ∧ 0 < (shortest G g).card ∧
  ∃ (η : ℝ) (D : ℕ), 0 < η ∧ 0 < D ∧
    ∀ (m : ℕ) (w : Wiring E m), ¬ G.HasSheet w →
      (∀ C ∈ circuits (G.lift w), g ≤ C.card) ∧
      BalancedAt G w g D (G.cycleRank / ((shortest G g).card:ℝ)) η
        (shortest (G.lift w) g)

private theorem warm_margin {r T κ B : ℝ} {g : ℕ}
    (hg : 1 ≤ g) (ht : 0 < T) (hp : 0 < κ) (hgap : r/T < κ) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, 0 < tanh J ∧ B*tanh J ≤ 1/2 ∧
      r * (1/κ + 2*B^(g+1)*tanh J) < T/(1+T*tanh J^g) := by
  have htanh : ContinuousAt tanh (0:ℝ) := by
    simp_rw [show tanh = fun t : ℝ => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.continuousAt.div continuous_cosh.continuousAt (cosh_pos _).ne'
  have hg0 : g ≠ 0 := by omega
  have a : ContinuousAt (fun J => r * (1/κ + 2*B^(g+1)*tanh J)) 0 :=
    continuousAt_const.mul (continuousAt_const.add (continuousAt_const.mul htanh))
  have b : ContinuousAt (fun J => T/(1+T*tanh J^g)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      (htanh.pow g))) (by simp [hg0])
  have hh : r * (1/κ + 2*B^(g+1)*tanh 0) < T/(1+T*tanh 0^g) := by
    simp only [tanh_zero,mul_zero,add_zero,zero_pow hg0,div_one,mul_one_div]
    rw [div_lt_iff₀ hp]
    linarith [(div_lt_iff₀ ht).mp hgap]
  have h1 := a.eventually_lt b hh
  have h2 := (htanh.const_mul B).eventually (gt_mem_nhds
    (show B*tanh 0 < 1/2 by simp))
  obtain ⟨j,hj,H⟩ := Metric.mem_nhds_iff.mp (h1.and h2)
  refine ⟨j/2,by positivity,fun J hJ => ?_⟩
  have aux := H (show J ∈ Metric.ball (0:ℝ) j by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hJ.1]; linarith [hJ.2])
  refine ⟨?_,le_of_lt aux.2,aux.1⟩
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith [hJ.1])))
    (by norm_num)) (cosh_pos _)

theorem tree_gap_lower {J : ℝ} (ht : 0 ≤ tanh J) (g : ℕ) :
    ((shortest G g).card / (1 + (shortest G g).card * tanh J^g)) * tanh J^g ≤
      G.excess (fun _ => J) 0 (treePressure G J) := by
  let x := (shortest G g).card * tanh J^g
  have hx : 0 ≤ x := by unfold x; positivity
  have hp : 0 < 1 + x := by positivity
  have low : x/(1+x) ≤ log (1+x) := by
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    have e : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
    linarith
  rw [div_mul_eq_mul_div]
  refine low.trans ?_
  rw [log_le_iff_le_exp hp,excess,exp_sub,exp_log (G.Z_pos ..),factor,
    mul_div_cancel_left₀ _ (exp_pos _).ne']
  exact lower G ht g

variable {G} {g : ℕ}

theorem CycleBalance.warm (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, G.CutBound (fun _ => J) 0 (treePressure G J) := by
  obtain ⟨hg,ht,η,D,hη,hD,bal⟩ := H
  let T : ℝ := (shortest G g).card
  let p := G.cycleRank / T
  let κ := p + η/D
  have hT : 0 < T := Nat.cast_pos.mpr ht
  have hgap : p < κ := lt_add_of_pos_right _ (by positivity)
  have hk : 0 < κ := lt_of_le_of_lt (show 0 ≤ p by unfold p; positivity) hgap
  obtain ⟨j,hj,Hj⟩ := warm_margin (B := alphabet E) hg hT hk hgap
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨ht,hθ,hmargin⟩ := Hj J hJ
  let t := tanh J
  let θ := alphabet E * t
  have hb := alphabet_ge E
  have hpos : 0 < θ := mul_pos (by linarith) ht
  have hlt : θ < 1 := hθ.trans_lt (by norm_num)
  have hpow : 0 < t^g := pow_pos ht _
  let b := (1/κ + 2*(alphabet E)^(g+1)*t)*t^g
  refine ⟨b,2*Fintype.card E,-log θ,g*g,by unfold b t; positivity,?_,
    by positivity,neg_pos.mpr (log_neg hpos hlt),?_⟩
  · unfold b
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hmargin hpow).trans_le (tree_gap_lower G ht.le g)
  intro m w h R hR
  obtain ⟨girth,prop⟩ := bal m w h
  have saved : (shortest (G.lift w) g).card ≤
      (1/κ:ℝ)*capacity G w R := by
    rw [one_div, inv_mul_eq_div,le_div_iff₀ hk,mul_comm]
    exact (prop.bound hg hD).trans (Nat.cast_le.mpr (capacity_mono hR))
  have u := gas_tail (R := R) ht.le hθ girth
  rw [← factor_cover,exp_le_exp] at u
  refine u.trans (add_le_add ?_ ?_)
  · have e : b = 1/κ*t^g + 2*θ^(g+1) := by
      unfold b θ; rw [mul_pow,pow_succ t]; ring
    rw [e]
    change _ + _ * (2 * θ^(g+1)) ≤ _
    linarith [mul_le_mul_of_nonneg_right saved hpow.le]
  · have pow : exp (- -log θ * R) = θ^R := by
      rw [neg_neg,mul_comm,exp_natCast_mul,exp_log hpos]
    rw [pow]
    have hl : θ^(R+1) ≤ θ^R := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hlt.le
    change _ * (2 * θ^(R+1)) ≤ _
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Fintype.card E:ℝ)*m by positivity)]

theorem CycleBalance.residual (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.ResidualEstimate (fun _ => J) 0 (treePressure G J) := by
  obtain ⟨j,hj,h⟩ := H.warm
  exact ⟨j,hj,fun J hJ => (h J hJ).residual⟩

end IsingGraphCovers.Graph
