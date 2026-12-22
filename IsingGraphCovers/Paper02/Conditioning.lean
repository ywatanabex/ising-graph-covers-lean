module
public import IsingGraphCovers.Paper02.RankTwo
public import IsingGraphCovers.Paper02.Surfaces

/-! From the indicator in Part I to the uniform probability measure
on connected wirings used in Part II. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Ensemble Residual
open scoped Topology Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {p t : ℝ}

def conditionalRate (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (p t : ℝ) (m : ℕ) :=
  (G.connectedCovers J h m).centered p (t*log m) / (m*log m)

theorem indicator_sum (m : ℕ) (q : ℝ) :
    indicatorMoment J h p G m q =
      (G.connectedCovers J h m).total q * exp (-(q*m*p)) / denom (Fintype.card E) m := by
  unfold indicatorMoment mean
  rw [← Finset.sum_filter,Finset.sum_subtype _
    (show ∀ w, w ∈ (Finset.univ.filter fun w : Wiring E m => (G.lift w).support.Connected)
      ↔ (G.lift w).support.Connected from fun _ => Finset.mem_filter_univ _)]
  rw [Ensemble.total,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [Ensemble.weight,← exp_add]
  apply congrArg exp
  change q * (log (G.coverZ J h w.val) - m*p) = q * log (G.coverZ J h w.val) + _
  ring

theorem normalization (m : ℕ) [Nonempty (G.ConnectedWiring m)] :
    conditionalRate G J h p t m = connectedRate G J h p t m - connectedRate G J h p 0 m := by
  let B := G.connectedCovers J h m
  have zero : B.total 0 = (Fintype.card (G.ConnectedWiring m) : ℝ) := by
    simp [Ensemble.total,Ensemble.weight]
  have pos := B.total_pos (t*log m)
  have pos' := B.total_pos 0
  rw [zero] at pos'
  rw [conditionalRate,connectedRate,connectedRate,zero_mul,indicator_sum,indicator_sum,
    ← sub_div,centered,Ensemble.moment,zero,log_div pos.ne' pos'.ne',
    log_div (mul_pos pos (exp_pos _)).ne' (denom_pos ..).ne',
    log_div (mul_pos pos' (exp_pos _)).ne' (denom_pos ..).ne',
    log_mul pos.ne' (exp_pos _).ne',log_mul pos'.ne' (exp_pos _).ne',log_exp,log_exp]
  ring

theorem conditional_limit (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {v : ℝ} (ht : Tendsto (connectedRate G J h p t) atTop (𝓝 v))
    (hz : Tendsto (connectedRate G J h p 0) atTop (𝓝 0)) :
    Tendsto (conditionalRate G J h p t) atTop (𝓝 v) := by
  have lim := ht.sub hz
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let _inst := Surfaces.connected_states hc hr n
  exact (normalization _).symm

end IsingGraphCovers.Orbits

namespace IsingGraphCovers.Triangles
open Real Filter Set Orbits Circuit
open scoped Topology Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : ℝ}

def ConditionedLaw (G : Graph V E) (J : ℝ) : Prop :=
  let f := conditionalRate G (fun _ => J) 0 (P G J)
  sSup {t | 0 ≤ t ∧ limsup (f t) atTop = 0} = 1/cycleGain 3 J ∧
  ∀ t ≥ (0:ℝ), Tendsto (f t) atTop (𝓝 (max 0 (t*cycleGain 3 J-1)))

theorem ConnectedLaw.condition (L : ConnectedLaw G J)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (hp : 0 < J) : ConditionedLaw G J := by
  have hz := L.2 0 le_rfl
  norm_num at hz
  have lim := fun t ht => conditional_limit hc hr (L.2 t ht) hz
  refine ⟨?_,lim⟩
  have ht : 0 < tanh J := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) (by norm_num)) (cosh_pos _)
  have hg : 0 < cycleGain 3 J :=
    log_pos (lt_add_of_pos_right _ (pow_pos ht _))
  apply threshold hg one_pos
  simpa using lim

/-- The leading terms in A(a,b) with both ensembles normalized separately,
and the all-cover coexistence window of A(b). -/
theorem two_triangles :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      BowtieLaw J ∧ ConditionedLaw bowtie J ∧ DiamondLaw J ∧ ConditionedLaw diamond J := by
  obtain ⟨j,hj,H⟩ := rank_two
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨b,x,d,y⟩ := H J hJ
  exact ⟨b,x.condition bConn bRank.ge hJ.1,d,y.condition dConn dRank.ge hJ.1⟩

end IsingGraphCovers.Triangles

namespace IsingGraphCovers.Triangles
open Orbits Circuit Set

/-- The same two connected thresholds and different all-cover thresholds. -/
theorem contrast :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      let b := fun _ : Fin 6 => J
      let d := fun _ : Fin 5 => J
      tau diamond d 0 (P diamond J) < sigma diamond d 0 (P diamond J) ∧
      sigma diamond d 0 (P diamond J) = sigma bowtie b 0 (P bowtie J) ∧
      sigma bowtie b 0 (P bowtie J) = tau bowtie b 0 (P bowtie J) := by
  obtain ⟨j,hj,H⟩ := rank_two
  refine ⟨j,hj,fun J hJ => ?_⟩
  obtain ⟨b,x,d,y⟩ := H J hJ
  exact ⟨d.1.trans_lt d.2.1,y.1.trans x.1.symm,x.1.trans b.1.symm⟩

end IsingGraphCovers.Triangles
