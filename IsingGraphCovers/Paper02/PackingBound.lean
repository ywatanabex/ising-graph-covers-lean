module
public import IsingGraphCovers.Paper02.Reserve
public import IsingGraphCovers.Paper02.RankTwo

/-! The short-circuit contribution costs exactly A per edge reserved.
Greedy packing pays for all remaining circuits up to any fixed radius.
In particular the bound does not require a simultaneous tree gauge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Hidden Finset Orbits Residual
open scoped Classical Topology
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {m g R : ℕ} {w : Wiring E m} {J t : ℝ}

theorem Separated.gas_bound (sep : Separated G g) (hg : ForestBelow G g)
    (gp : 1 ≤ g) (hr : 1 ≤ R) (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2)
    (sm : 2*(g+1:ℝ)^2*(alphabet E*t)^(g+1) ≤ log (1+t^g)) :
    gas (G.lift w) t ≤ exp (log (1+t^g) * capacity G w (g*R) +
      Fintype.card E * (m:ℝ) * (2 * (alphabet E*t)^(R+1))) := by
  let S := shortest (G.lift w) g
  let M := middle G w g R
  have mid := middle_girth (w := w) (R := R) hg
  obtain ⟨P,sub,co,pack⟩ := Packing.greedy ht ht' (sep.lift hg w) M mid
  have bd := Packing.reserve gp hr (sep.lift hg w) co (fun C h =>
    ⟨(mid C (sub h)).1,(mid C (sub h)).2,(mem_filter.mp (sub h)).2⟩)
  have cap : (S.card:ℝ) + P.card ≤ capacity G w (g*R) := by exact_mod_cast bd
  refine (product_middle ht ht' w g R).trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  have hh := pack.trans (mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg _))
  have hlog : 0 ≤ log (1+t^g) := log_nonneg (by simp [pow_nonneg ht])
  refine (add_le_add le_rfl hh).trans ?_
  rw [← add_mul,mul_comm _ ((capacity G w (g*R):ℝ))]
  exact mul_le_mul_of_nonneg_right cap hlog

variable [Fintype V]

theorem Separated.flat (sep : Separated G g) (hg : ForestBelow G g) (gp : 1 ≤ g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (h : Small E g J)
    (sm : 2*(g+1:ℝ)^2*(alphabet E*tanh J)^(g+1) ≤ cycleGain g J) :
    Tendsto (G.leading (fun _ => J) 0 (P G J) (1/cycleGain g J)) atTop (𝓝 0) := by
  let a := cycleGain g J
  let r := alphabet E * tanh J
  have ha : 0 < a := h.gain_pos
  have hp : 0 < r := mul_pos (by linarith [alphabet_ge E]) h.pos
  have low := h.strict hc hr
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [low_limit.eventually_const_lt hz,eventually_gt_atTop 1] with n l hn
    have b := range_bound hc hr low (one_div_pos.mpr ha).le hn
    exact l.trans_le (b.1.trans b.2.1)
  intro z hz
  let err := fun R : ℕ => (Fintype.card E:ℝ) * (2*r^(R+1)) / a
  have lim : Tendsto err atTop (𝓝 0) := by
    have lim' := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le
      (show r < 1 from h.half.trans_lt (by norm_num))
    simpa [err,pow_succ] using (((lim'.mul_const r).const_mul 2).const_mul
      (Fintype.card E:ℝ)).div_const a
  obtain ⟨R,hR,he⟩ := ((eventually_ge_atTop 1).and (lim.eventually_lt_const hz)).exists
  have vanish : Tendsto (fun n : ℕ => codeCost E (g*R) / log n + err R) atTop (𝓝 (err R)) := by
    simpa using (tendsto_const_nhds (x := codeCost E (g*R)) |>.div_atTop
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add_const (err R)
  filter_upwards [eventually_gt_atTop 1,vanish.eventually_lt_const he] with n hn l
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp := log_pos h1
  let U := err R * (n*log n)
  have up : G.logMoment (fun _ => J) 0 (P G J) (1/a) n ≤ n * codeCost E (g*R) + U := by
    rw [← exp_le_exp,Graph.logMoment,exp_centered]
    apply exp_bound (G := G) np
    intro w
    have b := sep.gas_bound (w := w) hg gp hR h.pos.le h.half sm
    rw [← factor_cover,exp_le_exp] at b
    apply exp_le_exp.mpr
    rw [P,Bethe.tree_eq _ h.pos.le h.bethe]
    refine (mul_le_mul_of_nonneg_left b (mul_nonneg (one_div_pos.mpr ha).le lp.le)).trans ?_
    change 1/a * log n * (a * _ + _ * _ * (2 * r^(R+1))) ≤ _
    unfold U err
    exact le_of_eq (by field_simp)
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right up (mul_pos np lp).le).trans
    (le_of_eq ?_)) l
  unfold U
  field_simp

end IsingGraphCovers.Circuit
