module
public import IsingGraphCovers.Paper01.FirstTransition
public import IsingGraphCovers.Paper01.LogWeight
public import IsingGraphCovers.Paper01.SplitSpin

/-! Applying the component recurrence to the actual centered moment. The
pointing identity on component types and the connected bounds are explicit inputs. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set Ensemble
open scoped Topology Classical

open PhaseDiagram
variable {I V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

def logMoment (t : ℝ) (N : ℕ) := (G.allCovers J h N).centered pB (t*log N)

def leading (t : ℝ) (N : ℕ) := G.logMoment J h pB t N / (N*log N)

def orbitZ (b t : ℝ) (N m : ℕ) :=
  exp ((G.allCovers J h m).centered pB (t*log N) + b*(log (m.factorial:ℝ)-m*log N))

/-- Finite-size identity required for the coefficient argument. Connected
input is separate and formulated entirely on T.B, the type sums. -/
structure OrbitInput (T : Types I) : Prop where
  rank : T.b = (G.cycleRank:ℝ)-1
  gain : ∀ (m : ℕ) (w : Wiring E m), m*pB ≤ log (G.coverZ J h w)
  point : ∀ t N (m : ℕ), 1 ≤ m → (m:ℝ) * G.orbitZ J h pB T.b t N m =
    ∑ j ∈ Finset.range m, ((m-j:ℕ):ℝ) * T.B t N (m-j) * G.orbitZ J h pB T.b t N j

variable {G J h pB} {T : Types I}

theorem OrbitInput.nonneg (H : G.OrbitInput J h pB T) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    0 ≤ G.logMoment J h pB t N := by
  have hl : 0 ≤ log N := by
    by_cases hn : N = 0
    · simp [hn]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  let A := G.allCovers J h N
  have hp := div_pos (A.total_pos (t*log N))
    (Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := Wiring E N)))
  rw [logMoment,centered,Ensemble.moment,sub_nonneg,le_log_iff_exp_le hp,le_div_iff₀ (by positivity)]
  rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun w _ => exp_le_exp.mpr ?_
  rw [mul_assoc (t*log N)]
  exact mul_le_mul_of_nonneg_left (H.gain N w) (mul_nonneg ht hl)

def OrbitInput.partition (H : G.OrbitInput J h pB T) : Types.Partition T where
  Z := G.orbitZ J h pB T.b
  zero t N := by
    simp [orbitZ,centered,Ensemble.moment,Ensemble.total,Ensemble.weight,allCovers,
      Residual.empty_Z]
  pos _ _ _ := exp_pos _
  point := H.point
  floor t ht N := by
    rw [orbitZ,exp_le_exp]
    have lo := H.nonneg ht N
    unfold logMoment at lo
    linarith [mul_le_mul_of_nonneg_left (Residual.factorial_gap N).1 T.pos.le]

theorem OrbitInput.limit_iff (H : G.OrbitInput J h pB T) (t v : ℝ) :
    Tendsto (G.leading J h pB t) atTop (𝓝 v) ↔
      Tendsto (H.partition.value t) atTop (𝓝 v) := by
  have diff : Tendsto (fun N => H.partition.value t N - G.leading J h pB t N)
      atTop (𝓝 0) := by
    have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun N : ℕ => -T.b / log N) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop L) tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 1] with N hn
      have hp : 1 < (N:ℝ) := by exact_mod_cast hn
      have h0 : 0 < (N:ℝ) := by linarith
      simp only [Types.Partition.value,partition,orbitZ,log_exp,leading,logMoment,
        ← sub_div,add_sub_cancel_left]
      rw [le_div_iff₀ (mul_pos h0 (log_pos hp)),mul_left_comm,div_mul_cancel₀ _ (log_pos hp).ne']
      linarith [mul_le_mul_of_nonneg_left (Residual.factorial_gap N).1 T.pos.le]
    filter_upwards [eventually_gt_atTop 1] with N hn
    have hp : 1 < (N:ℝ) := by exact_mod_cast hn
    simp only [Types.Partition.value,partition,orbitZ,log_exp,leading,logMoment,
      ← sub_div,add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos T.pos.le (Residual.factorial_gap N).2)
      (mul_nonneg (by positivity) (log_pos hp).le)
  constructor
  · intro l
    simpa [Function.comp_def] using diff.add l
  intro l
  simpa using l.sub diff

theorem OrbitInput.first (H : G.OrbitInput J h pB T) {σ : ℝ} (F : T.Boundary σ) :
    0 < T.critical σ ∧
    IsLUB {t | 0 ≤ t ∧ Tendsto (G.leading J h pB t) atTop (𝓝 0)}
      (min σ (sInf (range T.ratio))) ∧
    ∀ t ∈ Ico (0:ℝ) σ, ∃ v, T.Leads t v ∧ Tendsto (G.leading J h pB t) atTop (𝓝 v) := by
  refine ⟨F.pos,?_,?_⟩
  · simp_rw [H.limit_iff]
    exact F.threshold H.partition
  intro t ht
  obtain ⟨s,hs,hs'⟩ := exists_between ht.2
  simp_rw [H.limit_iff]
  exact Types.below H.partition ht.1 hs (F.2.1 s ⟨ht.1.trans_lt hs,hs'⟩)

theorem OrbitInput.diagram (H : G.OrbitInput J h pB T) {σ : ℝ} (F : T.Boundary σ)
    (gap : T.critical σ < σ) :
    ∃ S : Finset I, ∀ t ≥ (0:ℝ), ∃ v, T.Dominates t v S ∧ T.Leads t v ∧
      Tendsto (G.leading J h pB t) atTop (𝓝 v) := by
  simp_rw [H.limit_iff]
  exact F.all H.partition gap

end IsingGraphCovers.Graph
