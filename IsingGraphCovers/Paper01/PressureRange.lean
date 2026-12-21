module
public import IsingGraphCovers.Paper01.CapacityRank
public import IsingGraphCovers.Paper01.TreeBalance

/-! The deterministic cut inequality also gives the upper pressure bound.
With nonnegative gains this closes Theorem A(a) from temperature hypotheses. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set
open scoped Topology Classical

open Hidden Faces Residual Ensemble
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

theorem CutBound.section_free (H : G.CutBound J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {m : ℕ} (w : Wiring E m) (hn : ¬ G.HasSheet w) :
    G.gain J h pB w ≤ m * G.excess J h pB := by
  obtain ⟨b,C,c,R₀,hb,hgap,_,hpos,up⟩ := H
  obtain ⟨T⟩ := tree_of_rank hc hr
  have lim : Tendsto (fun R : ℕ => exp (-c*R)) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)
  have l := (lim.const_mul (C*m)).const_add ((m:ℝ)*G.excess J h pB)
  rw [mul_zero,add_zero] at l
  apply le_of_tendsto_of_tendsto tendsto_const_nhds l
  filter_upwards [eventually_ge_atTop R₀] with R hR
  refine (up m w hn R hR).trans (add_le_add ?_ le_rfl)
  have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (capacity_rank T hc w R)) hb
  rw [Nat.cast_mul] at h1
  exact h1.trans (by linarith [mul_le_mul_of_nonneg_left hgap.le (Nat.cast_nonneg (α := ℝ) m)])

theorem CutBound.upper (H : G.CutBound J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (n : ℕ) (w : Wiring E (n+1)) : G.normalized J h pB n w ≤ 1 := by
  obtain ⟨T⟩ := tree_of_rank hc hr
  let eqv : Wiring E (n+1) ≃ Wiring (Chord T) (n+1) × T.Potential (n+1) :=
    T.alignEquiv.trans (T.alignedEquiv.prodCongr (Equiv.refl _))
  obtain ⟨⟨t,g⟩,rfl⟩ := eqv.symm.surjective w
  change G.normalized J h pB n (G.relabel (liftTuple T t) g.val) ≤ 1
  rw [normalized,coverZ_relabel,← normalized,← units_ratio,div_le_iff₀ (size_pos n),one_mul]
  let S := fixed t
  have hs : S.card + (n+1-S.card) = n+1 :=
    Nat.add_sub_of_le (by simpa using S.card_le_univ)
  obtain ⟨v,hv⟩ := ext_surj (complement S) t (fun i hi => (mem_fixed ..).mp hi)
  have hn := (no_sheet_iff T v).mpr
    (Finset.mem_filter.mp ((exact_set _ _).mp (show fixed (extend (complement S) v) = S by
      rw [hv]))).2
  rw [← hv, units_extend J h T pB H.pos _ _ hs, size]
  conv_rhs => rw [← hs,Nat.cast_add]
  apply add_le_add le_rfl
  exact (div_le_iff₀ H.pos).mpr (H.section_free hc hr _ hn)

theorem CutBound.wiringLaw (H : G.CutBound J h pB)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hs : ∀ (m : ℕ) (w : Wiring E m), 0 ≤ G.gain J h pB w) :
    G.WiringLaw J h pB := by
  apply H.residual.wiringLaw hc hr H.pos
  intro n w
  refine ⟨div_nonneg (sub_nonneg.mpr ((le_div_iff₀ (size_pos n)).mpr ?_)) H.pos.le,
    H.upper hc hr n w⟩
  rw [mul_comm]
  exact sub_nonneg.mp (hs _ w)

end IsingGraphCovers.Graph

namespace IsingGraphCovers.Circuit
open Real Set Filter Bethe Ensemble
open scoped Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ}

/-- High temperature at zero field. No assumptions on the pressure or
on moments of the random cover. Includes the full interval bound and A(a). -/
theorem TreeBalance.wiringLaw (H : TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.UniformResidual (fun _ => J) 0 (pressure G 0 (fun _ => J)) ∧
      G.WiringLaw (fun _ => J) 0 (pressure G 0 (fun _ => J)) := by
  obtain ⟨j,hj,h⟩ := high_temperature_with_gain G H.lift
  exact ⟨j,hj,fun J hJ => ⟨(h J hJ).1.two_sided hc hr (h J hJ).2,
    (h J hJ).1.wiringLaw hc hr (h J hJ).2⟩⟩

/-- Closest replica zeros in this temperature range. -/
theorem TreeBalance.nearest (H : TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      ∃ x ∈ Ioo (0:ℝ) (1/G.cycleRank), log x = G.cycleRank * (x-1) ∧
        (∀ᶠ n in atTop, (G.allCovers (fun _ => J) 0 (n+1)).heights.Nonempty) ∧
        Tendsto (fun n => size n * sInf (G.allCovers (fun _ => J) 0 (n+1)).heights)
          atTop (𝓝 (π / ((log (G.Z (fun _ => J) 0)-pressure G 0 (fun _ => J))*(1-x)))) := by
  obtain ⟨j,hj,h⟩ := H.wiringLaw hc hr
  exact ⟨j,hj,fun J hJ => (h J hJ).2.nearest hr⟩

end IsingGraphCovers.Circuit
