module
public import IsingGraphCovers.Paper01.BetheEntropy
public import IsingGraphCovers.Paper01.HighTemperature

/-! Identification of the explicit zero-field pressure with the variational Bethe
maximum for all sufficiently small positive couplings, and the resulting (R). -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Bethe
open Real Filter Set
open scoped Topology Classical

open Finset Circuit
variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

def bonus (J : ℝ) (b : Table V E) (e : E) :=
  let x := b.1 (G.src e)
  let y := b.1 (G.dst e)
  let q := b.2 e
  joint x y q - binary x - binary y + J * corr x y q - log (cosh J)

def zeroFieldTree (_G : Graph V E) (J : E → ℝ) := (Fintype.card V:ℝ) * log 2 + ∑ e, log (cosh (J e))

theorem split_edges (J : E → ℝ) (b : Table V E) :
    objective G 0 J b - zeroFieldTree G J =
    (∑ v, (binary (b.1 v) - log 2)) + ∑ e, bonus G (J e) b e := by
  simp only [objective,zeroFieldTree,entropy,disagree,zero_mul,bonus,corr,
    mul_sub, mul_one]
  simp only [sum_sub_distrib,sum_add_distrib,Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul]
  ring_nf

theorem edges_upper {J : E → ℝ} (ht : ∀ e, 0 ≤ tanh (J e)) (hj : ∑ e, tanh (J e) ≤ 1/9)
    {b : Table V E} (hb : b ∈ feasible G) :
    objective G 0 J b ≤ zeroFieldTree G J := by
  let W := ∑ v, (2*b.1 v-1)^2
  have nn : 0 ≤ W := sum_nonneg (fun _ _ => sq_nonneg _)
  have single (v) : (2*b.1 v-1)^2 ≤ W :=
    single_le_sum (f := fun v => (2*b.1 v-1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  have per (e : E) : bonus G (J e) b e ≤ tanh (J e) * W := by
    obtain ⟨⟨a,d⟩,f⟩ := mem_iInter.mp hb.2 e
    have hp : 0 ≤ b.2 e := hb.1.2.1 e
    have h' : (2*b.1 (G.src e)-1)*(2*b.1 (G.dst e)-1) ≤ W := by
      nlinarith [single (G.src e),single (G.dst e),sq_nonneg (b.1 (G.src e) - b.1 (G.dst e))]
    refine (edge_upper _ _ _ (J e) hp a d f).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h' (ht e)
  have hi := sum_le_sum (s := Finset.univ) (fun e _ => per e)
  rw [← sum_mul] at hi
  have vert (v) : binary (b.1 v) - log 2 ≤ -((2*b.1 v-1)^2/9) := by
    linarith [binary_quad (x := b.1 v) (hb.1.1.1 v) (hb.1.1.2 v)]
  have hV := sum_le_sum (s := Finset.univ) fun v _ => vert v
  rw [sum_neg_distrib,← sum_div] at hV
  rw [← sub_nonpos,split_edges]
  apply (add_le_add hV hi).trans
  change -(W/9) + (∑ e, tanh (J e)) * W ≤ 0
  linarith [mul_le_mul_of_nonneg_right hj nn]

theorem edges_eq {J : E → ℝ} (ht : ∀ e, 0 ≤ tanh (J e)) (hj : ∑ e, tanh (J e) ≤ 1/9) :
    pressure G 0 J = zeroFieldTree G J := by
  have mx := maximum G 0 J
  let b : Table V E := (fun _ => 1/2, fun e => (1+tanh (J e))/4)
  have hb : b ∈ feasible G := by
    refine ⟨⟨⟨fun _ => ?_,fun _ => ?_⟩,⟨fun e => ?_,fun e => ?_⟩⟩,
      mem_iInter.mpr (fun e => ⟨⟨?_,?_⟩,?_⟩)⟩ <;>
      simp only [b, mem_ofPred_eq,Pi.one_apply,Pi.zero_apply]
    all_goals first | linarith | linarith [ht e,tanh_lt_one (J e)]
  apply le_antisymm
  · obtain ⟨u,hu,e⟩ := mx.1
    exact e ▸ edges_upper G ht hj hu
  have he : objective G 0 J b - zeroFieldTree G J = 0 := by
    rw [split_edges]
    simp only [b,bonus,edge_equal]
    simp only [binary_half,sub_self,Finset.sum_const_zero,add_zero]
  exact (sub_eq_zero.mp he).symm.le.trans (mx.2 ⟨_,hb,rfl⟩)

theorem const_tree (J : ℝ) : zeroFieldTree G (fun _ => J) = treePressure G J := by
  simp [zeroFieldTree,treePressure]

theorem split (J : ℝ) (b : Table V E) :
    objective G 0 (fun _ => J) b - treePressure G J =
    (∑ v, (binary (b.1 v) - log 2)) + ∑ e, bonus G J b e := by
  rw [← const_tree]
  exact split_edges G (fun _ => J) b

theorem tree_upper {J : ℝ} (ht : 0 ≤ tanh J) (hj : Fintype.card E * tanh J ≤ 1/9)
    {b : Table V E} (hb : b ∈ feasible G) :
    objective G 0 (fun _ => J) b ≤ treePressure G J := by
  rw [← const_tree]
  exact edges_upper G (J := fun _ => J) (fun _ => ht) (by simpa using hj) hb

theorem tree_eq {J : ℝ} (ht : 0 ≤ tanh J) (hj : Fintype.card E * tanh J ≤ 1/9) :
    pressure G 0 (fun _ => J) = treePressure G J := by
  rw [← const_tree]
  exact edges_eq G (fun _ => ht) (by simpa using hj)

variable [DecidableEq V] [DecidableEq E]

theorem warm_gain {J : ℝ} (ht : 0 ≤ tanh J) (hj : Fintype.card E * tanh J ≤ 1/9)
    (m : ℕ) (w : Wiring E m) :
    0 ≤ G.gain (fun _ => J) 0 (pressure G 0 (fun _ => J)) w := by
  rw [tree_eq G ht hj,← one_le_exp_iff,factor_cover]
  apply le_trans _ (lower _ ht 1)
  exact le_add_of_nonneg_right (by positivity)

/-- The residual bound and positivity of the true gap for the actual
variational Bethe maximum. The only input is the cycle hypothesis. -/
theorem high_temperature_with_gain {g : ℕ} (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.CutBound (fun _ => J) 0 (pressure G 0 (fun _ => J)) ∧
      ∀ m (w : Wiring E m), 0 ≤ G.gain (fun _ => J) 0 (pressure G 0 (fun _ => J)) w := by
  obtain ⟨j,hj,warm⟩ := H.warm
  have cont : ContinuousAt tanh (0:ℝ) := by
    simp_rw [show tanh = fun t : ℝ => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact continuous_sinh.continuousAt.div continuous_cosh.continuousAt (cosh_pos _).ne'
  obtain ⟨y,hy,hs⟩ := Metric.mem_nhds_iff.mp ((cont.const_mul (Fintype.card E:ℝ)).eventually
    (gt_mem_nhds (show (Fintype.card E:ℝ)*tanh 0 < 1/9 by simp)))
  refine ⟨min j (y/2),by positivity,fun J hJ => ?_⟩
  have ht : 0 ≤ tanh J := by
    rw [tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [hJ.1])))
      (by norm_num)) (cosh_pos _).le
  have hh : (Fintype.card E:ℝ) * tanh J ≤ 1/9 := le_of_lt (hs
    (show J ∈ Metric.ball (0:ℝ) y by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hJ.1]
      linarith [(le_min_iff.mp hJ.2).2]))
  refine ⟨?_,warm_gain G ht hh⟩
  rw [tree_eq G ht hh]
  exact warm J ⟨hJ.1,(le_min_iff.mp hJ.2).1⟩

theorem high_temperature {g : ℕ} (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.CutBound (fun _ => J) 0 (pressure G 0 (fun _ => J)) := by
  obtain ⟨j,hj,b⟩ := high_temperature_with_gain G H
  exact ⟨j,hj,fun J hJ => (b J hJ).1⟩

theorem high_residual {g : ℕ} (H : G.CycleBalance g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.ResidualEstimate (fun _ => J) 0 (pressure G 0 (fun _ => J)) := by
  obtain ⟨j,hj,h⟩ := high_temperature G H
  exact ⟨j,hj,fun J hJ => (h J hJ).residual⟩

end IsingGraphCovers.Bethe
