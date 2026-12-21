module
public import IsingGraphCovers.Paper01.CoverTypes

/-! Orbit counting for the true Ising partition sum. The connected
moment is unconditioned and uses the full labelled denominator. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

open Ensemble
variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (T : RootedTree G) (hc : G.support.Connected)
    (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

def scale (G : Graph V E) (N m : ℕ) :=
  exp (((G.cycleRank:ℝ)-1)*(log (m.factorial:ℝ) - m*log N))

def indicatorMoment (G : Graph V E) (m : ℕ) (q : ℝ) :=
  mean Finset.univ fun w : Wiring E m =>
    if (G.lift w).support.Connected then exp (q * (log (G.coverZ J h w) - m*pB)) else 0

include hc in
omit [DecidableEq E] in
theorem normalize (A : Finset (Wiring (Chord T) m)) (t : ℝ) (N : ℕ) :
    (mean A fun u => exp ((t*log N) * excessSum T J h pB m u)) * scale G N m =
      (∑ u ∈ A, mass T J h pB t N m u) / m.factorial := by
  have hp : 0 < (m.factorial:ℝ) := by positivity
  rw [mean,chords T hc,Finset.sum_div,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold scale mass denom
  apply (log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity))
  rw [log_mul (by positivity) (exp_pos _).ne',log_div (exp_pos _).ne' (by positivity),
    log_pow,log_div (exp_pos _).ne' hp.ne',log_exp,log_exp,log_exp]
  ring

theorem exp_centered (m : ℕ) (q : ℝ) :
    exp ((G.allCovers J h m).centered pB q) =
      mean Finset.univ (fun w => exp (q * (log (G.coverZ J h (M := m) w) - m*pB))) := by
  have hp : 0 < (G.allCovers J h m).moment q :=
    div_pos ((G.allCovers J h m).total_pos q) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [centered,exp_sub,exp_log hp,Ensemble.moment,mean,Wiring.count,Nat.cast_pow,
    denom,div_right_comm,Ensemble.total,Finset.sum_div]
  simp only [Ensemble.weight,Graph.allCovers,mul_sub,exp_sub,mul_assoc]

include hc in
theorem all_identity (m N : ℕ) (t : ℝ) :
    G.orbitZ J h pB (G.cycleRank- (1:ℝ)) t N m =
      allSum (mass T J h pB t N) m / m.factorial := by
  unfold Graph.orbitZ
  rw [exp_add,exp_centered,align_mean J h T (fun z => exp (t*log N * (log z - m*pB)))]
  exact normalize T hc J h pB _ _ _

variable {J h pB}

include hc in
theorem input (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB) :
    G.OrbitInput J h pB (table T hr H) := by
  refine ⟨rfl,all_nonneg T H,fun t N m _ => ?_⟩
  have eq (m : ℕ) : G.orbitZ J h pB (table T hr H).b t N m =
      allSum (mass T J h pB t N) m / m.factorial := all_identity T hc J h pB m N t
  simp_rw [eq,table_sum]
  exact Splits.point (split_mass T J h pB t N) m

include hc in
theorem connected_identity (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB) (m N : ℕ) (t : ℝ) :
    (table T hr H).B t N m = indicatorMoment J h pB G m (t*log N) * scale G N m := by
  rw [table_sum,connSum,← normalize T hc,indicatorMoment,
    align_invariant T _ (by intro w g; simp only [connected_relabel,Graph.coverZ_relabel])]
  unfold mean transitive
  rw [Finset.sum_filter]
  simp only [connected_tuple,excessSum]

end IsingGraphCovers.Orbits
