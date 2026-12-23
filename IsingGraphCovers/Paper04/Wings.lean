module
public import IsingGraphCovers.Paper04.ExactWindow

/-! The endpoint event saturates on either side of the exact window.
For finite offsets, conditioning on its complement selects the interior atom. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology
variable {J x s : ℝ} {q u : ℕ → ℝ}

theorem Endpoint.left (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop atBot) :
    Tendsto (fun n => mass J n (u n)) atTop (𝓝 0) := by
  have t := tendsto_exp_atBot.comp
    (tendsto_id.atBot_mul_const (jump_size H.toLaw jump))
  have l : Tendsto (profile J x) atBot (𝓝 0) := by
    have h := t.div (t.const_add 1) (by norm_num : (1:ℝ)+0 ≠ 0)
    rw [zero_div] at h
    exact h
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans (H.toLaw.mass_pos _ _),fun b hb => ?_⟩
  obtain ⟨s,hs⟩ := (l.eventually_lt_const hb).exists
  rw [profile_eq] at hs
  filter_upwards [eventually_ge_atTop 1,(H.logistic jump hq s).eventually_lt_const hs,
    hu.eventually (eventually_lt_atBot s)] with n hn ht h
  refine lt_trans (H.strict hn ?_) ht
  rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ (size_pos n),mul_comm]
  exact h

theorem Endpoint.right (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop atTop) :
    Tendsto (fun n => mass J n (u n)) atTop (𝓝 1) := by
  have t := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.atBot_mul_const (jump_size H.toLaw jump))
  have l : Tendsto (fun s => 1/(1+exp (-s*(gain J*(1-x))))) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).div (t.const_add 1)
      (by norm_num : (1:ℝ)+0 ≠ 0)
    rw [add_zero,div_one] at h
    exact h
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb =>
    Eventually.of_forall fun n => ((covers J n).eventMass_le_one (u n) (complete n)).trans_lt hb⟩
  obtain ⟨s,hs⟩ := (l.eventually_const_lt hb).exists
  filter_upwards [eventually_ge_atTop 1,(H.logistic jump hq s).eventually_const_lt hs,
    hu.eventually (eventually_gt_atTop s)] with n hn ht h
  refine ht.trans (H.strict hn ?_)
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (size_pos n),mul_comm]
  exact h

def interiorMean (J : ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) (q : ℝ) :=
  (∑ w ∈ (complete n)ᶜ, (covers J n).prob q w * f (pair J n w)) / (1-mass J n q)

theorem Endpoint.interior_window (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => interiorMean J f n (u n)) atTop (𝓝 (f (x,x))) := by
  have pos : 0 < 1-profile J x s := by
    rw [sub_pos,profile,div_lt_iff₀ (by positivity)]
    linarith
  have m := H.mass_window jump hq hu
  have lim := ((H.joint_window jump hq hu hf).sub (m.mul_const (f (1,1)))).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub m) pos.ne'
  rw [add_sub_cancel_right,mul_div_cancel_left₀ _ pos.ne'] at lim
  refine lim.congr fun n => ?_
  change (mean J f n (u n) - mass J n (u n) * f (1,1)) / (1-mass J n (u n)) = _
  rw [interiorMean,mean,← Finset.sum_add_sum_compl (complete n)]
  have eq : ∑ w ∈ complete n, (covers J n).prob (u n) w * f (pair J n w) =
      mass J n (u n) * f (1,1) := by
    rw [mass,eventMass,Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [pair,(H.top w).mp hw,Graph.sheetFraction,(complete_iff w).mp hw,
      show ((n+1:ℕ):ℝ) = size n from rfl,div_self (size_pos n).ne']
  rw [eq,add_sub_cancel_left]

end IsingGraphCovers.Tetrahedron
