module
public import IsingGraphCovers.Paper01.BetheWarm

/-! Deterministic hypotheses for the nonzero-field estimate. The estimates use
shortest-cycle and cut counts and have no averaging over wirings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Bethe
open Real Filter Set
open scoped Topology Classical

open Circuit Hidden
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (g : ℕ) (h : ℝ)

/-- The two deterministic bounds from the polymer expansion, with the leading
scale written as s J^g. The constants in the exponential remainder may depend
on J. At h = 0 the separate proof does not require this input. -/
def PolymerBounds : Prop :=
  ∃ (s K j : ℝ), 0 < s ∧ 0 ≤ K ∧ 0 < j ∧
    ∀ J ∈ Ioc (0:ℝ) j,
      1 + (shortest G g).card * (s-K*J) * J^g ≤
        exp (G.excess (fun _ => J) (fun _ => h) (pressure G h (fun _ => J))) ∧
      ∃ C ≥ (0:ℝ), ∃ c > (0:ℝ), ∀ (m : ℕ) (w : Wiring E m), ¬ G.HasSheet w →
        ∀ R ≥ g, ∀ F : Inputs E m,
        Hits F ((circuits (G.lift w)).filter fun A => A.card ≤ R) →
        G.gain (fun _ => J) (fun _ => h) (pressure G h (fun _ => J)) w ≤
          ((s+K*J) * (shortest (G.lift w) g).card + K*J*F.card)*J^g +
            C * m * exp (-c*R)

private theorem margin {κ r s T : ℝ} (K : ℝ) {g : ℕ} (hg : 1 ≤ g)
    (hκ : 0 < κ) (hr : r/T < κ) (hs : 0 < s) (hT : 0 < T) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      0 < 1 + T*(s-K*J)*J^g ∧
      r*((s+K*J)/κ + K*J)*(1+T*(s-K*J)*J^g) < T*(s-K*J) := by
  let p := fun J : ℝ => 1 + T*(s-K*J)*J^g
  let f := fun J : ℝ => T*(s-K*J) - r*((s+K*J)/κ + K*J)*p J
  have hp : 0 < p 0 := by simp [p, show g ≠ 0 by omega]
  have hf : 0 < f 0 := by
    simp only [f,p,zero_pow (show g ≠ 0 by omega),mul_zero,sub_zero,add_zero,mul_one,
      sub_pos,← mul_div_assoc]
    rw [div_lt_iff₀ hκ]
    linarith [mul_lt_mul_of_pos_right ((div_lt_iff₀ hT).mp hr) hs]
  have cp : Continuous p := by unfold p;fun_prop
  have cf : Continuous f := by unfold f;fun_prop
  obtain ⟨j,hj,H⟩ := Metric.mem_nhds_iff.mp
    ((cp.continuousAt.eventually (lt_mem_nhds hp)).and
      (cf.continuousAt.eventually (lt_mem_nhds hf)))
  refine ⟨j/2,by positivity,fun J hJ => ?_⟩
  have a := H (show J ∈ Metric.ball (0:ℝ) j by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hJ.1]; linarith [hJ.2])
  exact ⟨a.1,sub_pos.mp a.2⟩

variable {G g h}

theorem PolymerBounds.warm (H : PolymerBounds G g h) (bal : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.CutBound (fun _ => J) (fun _ => h) (pressure G h (fun _ => J)) := by
  obtain ⟨hg,ht,η,D,hη,hD,data⟩ := bal
  obtain ⟨s,K,j,hs,hK,hj,P⟩ := H
  let T : ℝ := (shortest G g).card
  let κ := G.cycleRank / T + η / D
  have hT : 0 < T := Nat.cast_pos.mpr ht
  have hκ : 0 < κ := by unfold κ;positivity
  have hgap : G.cycleRank / T < κ := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j',hj',bd⟩ := margin K hg hκ hgap hs hT
  refine ⟨min j j',lt_min hj hj',fun J hJ => ?_⟩
  obtain ⟨lb,C,hC,c,hc,ub⟩ := P J ⟨hJ.1,(le_min_iff.mp hJ.2).1⟩
  obtain ⟨hp,hm⟩ := bd J ⟨hJ.1,(le_min_iff.mp hJ.2).2⟩
  have hpos := hJ.1
  let b := ((s+K*J)/κ+K*J)*J^g
  refine ⟨b,C,c,g*g,by unfold b;positivity,?_,hC,hc,?_⟩
  · have l := (log_le_iff_le_exp hp).mpr lb
    have inv := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ hp] at inv
    apply lt_of_lt_of_le _ l
    apply lt_of_mul_lt_mul_right _ hp.le
    unfold b
    linarith [mul_lt_mul_of_pos_right hm (pow_pos hpos g)]
  intro m w hn R hR
  have hr : g ≤ R := le_trans (Nat.le_mul_of_pos_right _ hg) hR
  obtain ⟨F,hit,bdF⟩ := cut_bound (G := G) (w := w) (R := R)
    ((circuits (G.lift w)).filter fun A => A.card ≤ R)
    (fun A hA => detours (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      (Finset.mem_filter.mp hA).2)
  have hsn : ((shortest (G.lift w) g).card:ℝ) ≤ (capacity G w R:ℝ)/κ := by
    rw [le_div_iff₀ hκ,mul_comm]
    exact ((data m w hn).2.bound hg hD).trans (Nat.cast_le.mpr (capacity_mono hR))
  refine (ub m w hn R hr F hit).trans (add_le_add ?_ le_rfl)
  unfold b
  rw [mul_right_comm _ (J^g)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpos.le _)
  have h1 := mul_le_mul_of_nonneg_left hsn (show 0 ≤ s+K*J by positivity)
  rw [← mul_div_assoc,← div_mul_eq_mul_div] at h1
  rw [add_mul ((s+K*J)/κ)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bdF) (by positivity))

theorem PolymerBounds.residual (H : PolymerBounds G g h) (bal : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.ResidualEstimate (fun _ => J) (fun _ => h) (pressure G h (fun _ => J)) := by
  obtain ⟨j,hj,p⟩ := H.warm bal
  exact ⟨j,hj,fun J hJ => (p J hJ).residual⟩

end IsingGraphCovers.Bethe
