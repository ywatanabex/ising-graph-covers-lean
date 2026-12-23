module
public import IsingGraphCovers.Paper04.OutsideCost
public import IsingGraphCovers.Paper04.ConnectedSelection

/-! Uniform subexponential residual bound for the connected diamond window. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Hidden Circuit
variable {J : ℝ}

theorem sublinear {d : ℝ} (hd : 0 < d) (C : ℝ) :
    Tendsto (fun n => C*size n^(1-d)/size n) atTop (𝓝 0) := by
  have a := ((tendsto_rpow_atTop hd).comp size_atTop).inv_tendsto_atTop.const_mul C
  rw [mul_zero] at a
  refine a.congr fun n => ?_
  rw [mul_div_assoc,sub_eq_add_neg,rpow_add (size_pos n),rpow_one,rpow_neg (size_pos n).le,
    mul_div_cancel_left₀ _ (size_pos n).ne']
  rfl

theorem completion_bound (H : Law J) (h : Small E 3 J) : CompletionBound J := by
  have ha : 0 < value J := aDia_pos h.pos
  have hb := aTri_pos h.pos
  have gap : 2/value J < 1/aTri (tanh J) := by
    rw [div_lt_div_iff₀ ha hb,one_mul]
    exact aDia_gt_two_aTri h.pos (tanh_lt_one J)
  obtain ⟨L,lo,hi⟩ := exists_between gap
  have hl := lt_trans (div_pos (by norm_num : (0:ℝ) < 2) ha) lo
  let δ := (1-L*aTri (tanh J))/3
  have hd : 0 < δ := div_pos (sub_pos.mpr ((lt_div_iff₀ hb).mp hi)) (by norm_num)
  have sl : L*aTri (tanh J) ≤ 1-3*δ := by unfold δ; linarith
  let α := δ/(1+log (alphabet E))
  have hlg := log_nonneg (alphabet_ge E)
  have hα : 0 < α := by unfold α; positivity
  have hcode : α*log (alphabet E) ≤ δ := by
    unfold α
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  let C := 2*(Fintype.card E:ℝ)
  have cpos := decay_pos h
  have est := restricted_power E hl hb.le sl hα hcode cpos (by unfold C; positivity : 0 ≤ C)
  have lim := (sublinear (by positivity : 0 < α*decay J/2) (L*C*exp (decay J))).add
    (sublinear hd C)
  rw [zero_add] at lim
  refine ⟨L,lo,fun ε he => ?_⟩
  filter_upwards [lim.eventually_lt_const he,(tendsto_add_atTop_nat 1).eventually est,
    eventually_ge_atTop 1] with n small bound hn d hd'
  let m := n+1
  let a := canonical hd'
  let X := fun w : Wiring E m => base.gain (couplings J) 0 (P J) w - value J*count (profile w)
  have z := bound (L*log (size n)) ⟨mul_nonneg hl.le (log_nonneg (by
    unfold size; exact_mod_cast (Nat.le_add_left 1 n))),le_rfl⟩
    (completions a) (population m d ∩ completions a) X
  have h₀ : 0 < ((completions a).card:ℝ) := by rw [completion_count hd']; positivity
  rw [completionMean,div_le_iff₀ h₀,mul_comm (exp _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show L*C*exp (decay J) * size n^(1-α*decay J/2)+C*size n^(1-δ) ≤ size n*ε by
      rw [← add_div,div_lt_iff₀ (size_pos n)] at small
      rw [mul_comm (size n)]; exact small.le)) h₀.le)
  apply z
  intro w hw R hr
  obtain ⟨p,c⟩ := mem_inter.mp hw
  have no := connected_no_section conn rank_ge (by unfold m; omega : 1 < m)
    (mem_filter.mp p).2.1
  obtain ⟨A,F,sub,dis,cover,res,cost⟩ := extra no h.pos (tanh_lt_one J)
  obtain ⟨S,ds,sh,u⟩ := decode_bound H h h.cost sub dis cover res cost hr
  exact ⟨S,⟨sh.reads,preserves a c ds⟩,u⟩

theorem local_bounds (H : Law J) (h : Small E 3 J) : LocalBounds J :=
  (completion_bound H h).localBounds

/-- Pressure and concentration hold for all sufficiently small positive couplings,
for the genuine connected Ising ensemble, with arbitrary converging offsets. -/
theorem critical_window : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
    (∀ (v : ℕ → ℝ) (y : ℝ), Tendsto v atTop (𝓝 y) →
      Tendsto (fun n => (model J n).centered (P J) (order J n (v n))/size n)
        atTop (𝓝 (maximum (value J*y))) ∧
      ∀ ε > (0:ℝ), Tendsto (fun n => (model J n).eventMass (order J n (v n))
        (deviation J (response (value J*y)) ε n)) atTop (𝓝 0)) ∧
    ∀ x ∈ Set.Ioo (0:ℝ) 1, ∃ y : ℝ, ∀ ε > (0:ℝ),
      Tendsto (fun n => (model J n).eventMass (order J n y)
        (deviation J x ε n)) atTop (𝓝 0) := by
  obtain ⟨a,ha,u⟩ := all_covers
  obtain ⟨b,hb,t⟩ := small_interval E 3
  refine ⟨min a b,lt_min ha hb,fun J hJ => ?_⟩
  have H := u J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩
  have h := t J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩
  have B := local_bounds H h
  exact ⟨fun _ _ hv => ⟨variational H h.pos B hv,fun _ he => concentration H h.pos B hv he⟩,
    fun _ hx => selectable H h.pos B hx⟩

end IsingGraphCovers.Tetrahedron.Diamond
