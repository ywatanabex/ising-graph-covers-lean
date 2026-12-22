module
public import IsingGraphCovers.Paper02.SplitCuts
public import IsingGraphCovers.Paper01.OneTransition
public import IsingGraphCovers.Paper02.SurfaceWindow

/-! The exact cost per hidden input for a family of fundamental circuits.
In the presence of an excess gain this gives Part I's residual estimate. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set Hidden Ensemble
open scoped Topology Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} {T : Finset E} {J : ℝ}

def cycleGain (g : ℕ) (J : ℝ) := log (1 + tanh J ^ g)

structure Small (E : Type) [Fintype E] (g : ℕ) (J : ℝ) : Prop where
  pos : 0 < tanh J
  half : alphabet E * tanh J ≤ 1/2
  bethe : Fintype.card E * tanh J ≤ 1/9
  cost : 2 * (alphabet E * tanh J)^(g+1) ≤ cycleGain g J

theorem small_interval_with (E : Type) [Fintype E] (g : ℕ) (K : ℝ) (hk : 2 ≤ K) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, Small E g J ∧
      K * (alphabet E * tanh J)^(g+1) ≤ cycleGain g J := by
  have tc : Continuous tanh := by
    simp_rw [show tanh = fun t : ℝ => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun x => (cosh_pos _).ne'
  have near : ∀ᶠ u in 𝓝 (0:ℝ), alphabet E * tanh u < 1/2 ∧
      Fintype.card E * tanh u < 1/9 ∧
      K * alphabet E^(g+1) * tanh u * (1 + tanh u ^ g) < 1 := by
    apply Filter.Eventually.and
    · exact (tc.const_mul _).continuousAt.eventually (gt_mem_nhds (by simp))
    apply Filter.Eventually.and
    · exact (tc.const_mul _).continuousAt.eventually (gt_mem_nhds (by simp))
    exact (show Continuous (fun u => K * alphabet E^(g+1) * tanh u * (1 + tanh u ^ g))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ/2,by positivity,fun u hu => ?_⟩
  obtain ⟨half,bet,sm⟩ := h (show u ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1]; linarith [hu.2])
  have t : 0 < tanh u := by
    rw [tanh_eq_sinh_div_cosh,sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith [hu.1])))
      (by norm_num)) (cosh_pos _)
  suffices cut : K * (alphabet E * tanh u)^(g+1) ≤ cycleGain g u by
    have hA : 0 < alphabet E := by linarith [alphabet_ge E]
    exact ⟨⟨t,half.le,bet.le,(mul_le_mul_of_nonneg_right hk (by positivity)).trans cut⟩,cut⟩
  have h1 : 0 < 1+tanh u ^ g := by positivity
  have logb := log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [log_inv] at logb
  have eq : tanh u ^ g / (1+tanh u ^ g) = 1-(1+tanh u ^ g)⁻¹ := by field_simp; ring
  apply le_trans _ (show tanh u ^ g / (1+tanh u ^ g) ≤ cycleGain g u by
    unfold cycleGain; linarith)
  rw [le_div_iff₀ h1,mul_pow,pow_succ (tanh u)]
  linarith [mul_le_mul_of_nonneg_right sm.le (pow_nonneg t.le g)]

theorem small_interval (E : Type) [Fintype E] (g : ℕ) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, Small E g J := by
  obtain ⟨j,hj,h⟩ := small_interval_with E g 2 le_rfl
  exact ⟨j,hj,fun _ hJ => (h _ hJ).1⟩

omit [DecidableEq E] in
theorem Small.gain_pos (h : Small E g J) : 0 < cycleGain g J :=
  log_pos (lt_add_of_pos_right _ (pow_pos h.pos g))

omit [DecidableEq E] in
theorem Small.decay (h : Small E g J) (hg : 0 < g) :
    0 < -log (alphabet E * tanh J) / g := by
  exact (div_pos (neg_pos.mpr (log_neg
    (mul_pos (by linarith [alphabet_ge E]) h.pos) (by linarith [h.half]))) (by positivity))

theorem Frame.bound (F : Frame G T g) (hg : 1 ≤ g) (h : Small E g J)
    {m : ℕ} (w : Wiring E m)
    (out : ∀ l : V → Equiv.Perm (Fin m),
      (∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) →
      ∀ C, IsCircuit (G.lift w) C → C.card ≠ g → ¬ C ⊆ same G w l)
    (R : ℕ) (hr : g ≤ R) :
    G.gain (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) w ≤
      cycleGain g J * capacity G w R + 2 * Fintype.card E * m *
        exp (-(-log (alphabet E * tanh J) / g) * R) := by
  have gp : 0 < g := hg
  have hR : 1 ≤ R/g := (Nat.le_div_iff_mul_le gp).mpr (by simpa)
  have hh := sharp_tail F hg out hR h.pos.le h.half h.cost
  rw [Bethe.tree_eq _ h.pos.le h.bethe]
  rw [← factor_cover,exp_le_exp] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (capacity_mono (Nat.div_mul_le_self R g))) h.gain_pos.le) ?_)
  let u := alphabet E * tanh J
  have up : 0 < u := mul_pos (by linarith [alphabet_ge E]) h.pos
  have lg : log u < 0 := log_neg up (h.half.trans_lt (by norm_num))
  have h1 : (R:ℝ) / g ≤ (↑(R/g + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < g)]
    exact_mod_cast (Nat.lt_mul_div_succ R gp).le.trans_eq (Nat.mul_comm _ _)
  have hl : u^(R/g+1) ≤ exp (-(-log u / g) * R) := by
    rw [← exp_log (pow_pos up _),log_pow,exp_le_exp,neg_div,neg_neg,div_mul_eq_mul_div]
    rw [mul_comm (log u),mul_div_right_comm]
    exact mul_le_mul_of_nonpos_right h1 lg.le
  change _ * (2 * u^(R/g+1)) ≤ _
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Fintype.card E:ℝ)*m by positivity)]

theorem Frame.cut (F : Frame G T g) (hg : 1 ≤ g) (h : Small E g J)
    (strict : G.cycleRank * cycleGain g J <
      G.excess (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J))) :
    G.CutBound (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) :=
  ⟨cycleGain g J,2 * Fintype.card E,_,g,h.gain_pos.le,strict,by positivity,
    h.decay hg,fun _ w hn =>
    F.bound hg h w (fun _ e _ => F.escape hn e)⟩
end IsingGraphCovers.Circuit
