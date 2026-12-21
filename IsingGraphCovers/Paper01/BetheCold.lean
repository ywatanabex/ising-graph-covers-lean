module
public import IsingGraphCovers.Paper01.BetheTables
public import IsingGraphCovers.Paper01.LowTemperature

/-! Zero-temperature limit of the actual variational Bethe pressure. Compactness
makes the conclusion uniform in the ratios of the couplings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Bethe
open Real Filter Set
open scoped Topology Classical

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def cost (b : Table V E) := ∑ e, disagree G b e

theorem zero_cost (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {b : Table V E} (hb : b ∈ feasible G) (h : cost G b = 0) : entropy G b ≤ 0 := by
  have eqs (e : E) : b.1 (G.src e) = b.2 e ∧ b.1 (G.dst e) = b.2 e := by
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => disagree_nn G hb e)).mp h
      e (Finset.mem_univ _)
    obtain ⟨a,d⟩ := offdiag G hb e
    unfold disagree at he
    constructor <;> linarith
  let v₀ := Classical.choice hc.nonempty
  let x := b.1 v₀
  have h1 (v) : b.1 v = x := Piece.along G b.1
    (fun e => (eqs e).1.trans (eqs e).2.symm) (hc.preconnected v v₀)
  have h2 (e) : b.2 e = x := (eqs e).1.symm.trans (h1 _)
  have h3 : joint x x x = binary x := by simp [joint,binary,ent]
  have hx : 0 ≤ x := hb.1.1.1 v₀
  have hx' : x ≤ 1 := hb.1.1.2 v₀
  have hbin : 0 ≤ binary x :=
    add_nonneg (neg_nonneg.mpr (mul_log_nonpos hx hx'))
      (neg_nonneg.mpr (mul_log_nonpos (by linarith) (by linarith)))
  have he : Fintype.card V ≤ Fintype.card E := by
    unfold Graph.cycleRank Graph.components at hr
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr
    omega
  simp only [entropy,h1,h2,h3,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he : (Fintype.card V:ℝ) ≤
    Fintype.card E) hbin]

private theorem envelope (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {ε : ℝ} (he : 0 < ε) :
    ∃ L ≥ (0:ℝ), ∀ b ∈ feasible G, entropy G b < ε + 2 * L * cost G b := by
  have hn (b) (hb : b ∈ feasible G) : 0 ≤ cost G b :=
    Finset.sum_nonneg fun e _ => disagree_nn G hb e
  let B := feasible G ∩ {b | ε ≤ entropy G b}
  by_cases h : B.Nonempty
  · have hB : IsCompact B := (compact G).inter_right
      (isClosed_le continuous_const (cont_entropy G))
    have hcost : Continuous (cost G) := by unfold cost disagree;fun_prop
    obtain ⟨u,hu,lo⟩ := hB.exists_isMinOn h hcost.continuousOn
    obtain ⟨v,hv,hi⟩ := hB.exists_isMaxOn h (cont_entropy G).continuousOn
    have hpos : 0 < cost G u := (hn _ hu.1).lt_of_ne (fun e =>
      (he.trans_le hu.2).not_ge (zero_cost G hc hr hu.1 e.symm))
    let L := entropy G v / cost G u
    have hL : 0 ≤ L := div_nonneg (he.trans_le hv.2).le hpos.le
    refine ⟨L,hL,fun b hb => ?_⟩
    by_cases hm : ε ≤ entropy G b
    · have h1 : entropy G b ≤ entropy G v := hi ⟨hb,hm⟩
      have h2 : cost G u ≤ cost G b := lo ⟨hb,hm⟩
      have eq : L*cost G u = entropy G v := div_mul_cancel₀ _ hpos.ne'
      linarith [mul_le_mul_of_nonneg_left h2 hL,mul_nonneg hL (hn b hb)]
    linarith [mul_nonneg hL (hn b hb)]
  exact ⟨0,le_rfl,fun b hb => by simpa using lt_of_not_ge (show ¬ε ≤ entropy G b from
    fun h' => h ⟨b,hb,h'⟩)⟩

theorem ground_limit (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (h : ℝ) :
    Cold.GroundLimit G h (pressure G h) := by
  intro ε he
  obtain ⟨L,_,bd⟩ := envelope G hc hr he
  refine ⟨L,fun J hJ => ⟨ground_le ..,?_⟩⟩
  obtain ⟨b,hb,eq⟩ := (maximum G h J).1
  have energy : L * cost G b ≤ ∑ e, J e * disagree G b e := by
    rw [cost,Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hJ e) (disagree_nn G hb e)
  have field : (∑ v, h*(2*b.1 v-1)) ≤ (Fintype.card V:ℝ)*|h| := by
    simp only [← Finset.card_univ (α := V), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv : 0 ≤ b.1 v := hb.1.1.1 v
    have hv' : b.1 v ≤ 1 := hb.1.1.2 v
    rcases le_total 0 h with h'|h'
    · rw [abs_of_nonneg h'];nlinarith
    rw [abs_of_nonpos h'];nlinarith
  rw [← eq,objective,Cold.ground]
  linarith [bd b hb]

variable [DecidableEq V] [DecidableEq E]

/-- Low-temperature (R) for the Bethe maximum, conditional only on the
large-component deterministic estimate from §3. -/
theorem low_temperature (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (h : ℝ)
    (H : Cold.LargeComponentEstimate G h (pressure G h)) :
    ∃ L : ℝ, ∀ J, (∀ e, L ≤ J e) →
      G.ResidualEstimate J (fun _ => h) (pressure G h J) :=
  Cold.residual hc hr (ground_limit G hc hr h) H

end IsingGraphCovers.Bethe
