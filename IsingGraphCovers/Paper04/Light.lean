module
public import IsingGraphCovers.Paper04.Sparse

/-! A common high-temperature interval with room below the isolated triangle exponent. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

def speed := 2*(1+log (alphabet E))
def slope (J : ℝ) := 1/aTri (tanh J)
def overheadCost (J : ℝ) :=
  slope J * (2*Fintype.card E) * exp speed + 2*Fintype.card E

structure Light (J : ℝ) : Prop where
  small : Small E 3 J
  cheap : 20*(alphabet E*tanh J)^4 ≤ aTri (tanh J)
  fast : speed ≤ decay J
  room : 7/10 < power J

theorem interval : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j, Light J := by
  have tc : Continuous tanh := by
    simp_rw [show tanh = fun t : ℝ => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.div continuous_cosh fun x => (cosh_pos _).ne'
  have near : ∀ᶠ u in 𝓝 (0:ℝ), alphabet E * tanh u < exp (-3*speed) ∧
      7*(4+3*tanh u)*(1+tanh u^3) < 30 := by
    apply Filter.Eventually.and
    · exact (tc.const_mul _).continuousAt.eventually (gt_mem_nhds (by simp; exact exp_pos _))
    exact (show Continuous (fun u => 7*(4+3*tanh u)*(1+tanh u^3))
      by fun_prop).continuousAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨a,ha,sm⟩ := small_interval_with E 3 20 (by norm_num)
  refine ⟨min a (δ/2),lt_min ha (by positivity),fun J hj => ?_⟩
  obtain ⟨hs,l⟩ := sm J ⟨hj.1,hj.2.trans (min_le_left ..)⟩
  obtain ⟨f,r⟩ := h (show J ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hj.1]
    linarith [hj.2.trans (min_le_right ..)])
  have ht := hs.pos
  refine ⟨hs,l,?_,?_⟩
  · have pos := mul_pos (by linarith [alphabet_ge E] : 0 < alphabet E) ht
    unfold decay
    linarith [(log_lt_iff_lt_exp pos).mpr f]
  let t := tanh J
  have hp : 0 < t := ht
  have low : t^3/(1+t^3) ≤ aTri t := by
    have u := log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+t^3 by positivity))
    rw [log_inv] at u
    have e : t^3/(1+t^3) = 1-(1+t^3)⁻¹ := by field_simp; ring
    unfold aTri
    linarith
  have high : aK4 t ≤ t^3*(4+3*t) := by
    unfold aK4
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+4*t^3+3*t^4)]
  rw [power,lt_div_iff₀ (aK4_pos ht)]
  have k : 7*(t^3*(4+3*t)) < 30*(t^3/(1+t^3)) := by
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    change 7*(4+3*t)*(1+t^3) < 30 at r
    linarith only [mul_lt_mul_of_pos_left r (pow_pos hp 3)]
  change 7/10 * aK4 t < 3*aTri t
  linarith

variable {J : ℝ}

theorem Light.tail (h : Light J) (H : Law J) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ q ∈ Set.Icc (0:ℝ) (slope J*log m),
      ∀ r : ℝ, Tail m J q r (overheadCost J * (m:ℝ)^(7/10:ℝ)) := by
  let δ : ℝ := 3/10
  let α := δ/(1+log (alphabet E))
  have hd : 0 < δ := by norm_num [δ]
  have hlg := log_nonneg (alphabet_ge E)
  have hα : 0 < α := by unfold α; positivity
  have radius : α*log (alphabet E) ≤ δ := by
    unfold α
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have eq : α*speed/2 = δ := by
    unfold α speed
    field_simp
  have ha := aTri_pos h.small.pos
  have hl : 0 < slope J := one_div_pos.mpr ha
  let B := 2*(alphabet E*tanh J)^4
  have sl : slope J*B ≤ 1-3*δ := by
    unfold slope B
    rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    unfold δ
    linarith [h.cheap]
  have e := restricted_power E hl (by unfold B; positivity) sl hα radius
    (by unfold speed; positivity : 0 < speed) (by positivity : 0 ≤ 2*(Fintype.card E:ℝ))
  rw [eq,show 1-δ = 7/10 by norm_num [δ]] at e
  filter_upwards [e] with m hm nz q hq r s
  unfold overheadCost
  rw [add_mul]
  apply hm q hq
  intro w hw R hr
  obtain ⟨v,cl,_⟩ := (mem_filter.mp hw).2
  have res : Reserved w (region s) ∅ := by simp [Reserved]
  have cost : part (base.lift w) (region s) (tanh J) ≤
      exp (charge (tanh J) s + B*(∅ : SetOf m).card) := by simp [v.2.2.2]
  obtain ⟨A,dis,sh,bd⟩ := decode_bound H h.small (le_refl B)
    (Finset.Subset.refl _) (by simp) cl res cost hr
  refine ⟨A,⟨sh.reads,unchanged v.2.1 _ dis⟩,bd.trans ?_⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.fast) (Nat.cast_nonneg R)))
      (by positivity))

end IsingGraphCovers.Tetrahedron.Inventory
