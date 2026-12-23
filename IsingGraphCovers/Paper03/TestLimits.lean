module
public import IsingGraphCovers.Paper03.Potentials
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Determining convergence of conjugation-symmetric circle measures
from their potentials. Tests are allowed to be arbitrary off the circle. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circle
open Finset Real Filter Topology Cycles
open scoped ComplexConjugate

def avg (s : Multiset ℂ) (f : ℂ → ℝ) := (s.map f).sum / s.card

variable {s : ℕ → Multiset ℂ} {f g : ℂ → ℝ}

def Stable (s : ℕ → Multiset ℂ) (f : ℂ → ℝ) :=
  ∃ b, Tendsto (fun n => avg (s n) f) atTop (𝓝 b)

theorem Stable.add (a : Stable s f) (b : Stable s g) : Stable s (fun z => f z + g z) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨u+v,(hu.add hv).congr (fun n => by simp [avg,Multiset.sum_map_add,add_div])⟩

theorem Stable.scale (a : Stable s f) (t : ℝ) : Stable s (fun z => t * f z) := by
  obtain ⟨u,hu⟩ := a
  exact ⟨t*u,(hu.const_mul t).congr fun n => by simp [avg,Multiset.sum_map_mul_left,mul_div_assoc]⟩

theorem stable_sum (F : ℕ → ℂ → ℝ) (a : Finset ℕ) (h : ∀ j ∈ a, Stable s (F j)) :
    Stable s (fun z => ∑ j ∈ a, F j z) := by
  induction a using Finset.induction_on with
  | empty => exact ⟨0,by simp [avg]⟩
  | @insert i a hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

structure Supported (s : ℕ → Multiset ℂ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < (s n).card
  circle : ∀ n, ∀ z ∈ s n, ‖z‖ = 1

theorem Supported.const (H : Supported s) (t : ℝ) : Stable s (fun _ => t) := by
  refine ⟨t,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [H.pos] with n hn
  simp [avg,Multiset.map_const',Multiset.sum_replicate]
  field_simp

theorem Supported.equal (H : Supported s) (a : Stable s f)
    (h : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) : Stable s g := by
  obtain ⟨b,hb⟩ := a
  refine ⟨b,hb.congr fun n => ?_⟩
  rw [avg,avg,Multiset.map_congr rfl (fun z hz => h z (H.circle n z hz))]

private theorem avg_bound {u : Multiset ℂ} (hu : 0 < u.card) {ε : ℝ}
    (h : ∀ z ∈ u, |f z - g z| ≤ ε) : |avg u f - avg u g| ≤ ε := by
  have b := Multiset.sum_map_le_sum_map (fun _ => -ε) (fun z => f z - g z)
    (fun z hz => (abs_le.mp (h z hz)).1)
  have c := Multiset.sum_map_le_sum_map (fun z => f z - g z) (fun _ => ε)
    (fun z hz => (abs_le.mp (h z hz)).2)
  simp only [Multiset.sum_map_sub,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul] at b c
  rw [avg,avg,← sub_div,abs_le]
  constructor <;> field_simp <;> linarith

theorem Supported.approx (H : Supported s)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Stable s g ∧ ∀ z : ℂ, ‖z‖ = 1 → |g z - f z| ≤ ε) :
    Stable s f := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨g,⟨a,ha⟩,hg⟩ := h (ε/4) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.pos.and (Metric.tendsto_nhds.mp ha
    (ε/4) (by positivity)))
  have close (n : ℕ) (hn : N ≤ n) : |avg (s n) f - a| < ε/2 := by
    obtain ⟨p,q⟩ := hN n hn
    rw [Real.dist_eq] at q
    have t := avg_bound (f := g) (g := f) p (fun z hz => hg z (H.circle n z hz))
    rw [abs_lt] at q ⊢
    rw [abs_le] at t
    constructor <;> linarith
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [abs_lt.mp (close m hm),abs_lt.mp (close n hn)]

theorem re_le {z : ℂ} (h : ‖z‖ = 1) : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq h

theorem small_log (H : Supported s) (hp : ∀ h, Stable s (potential h))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ t ≤ δ ∧ Stable s (fun z => log (1-t*z.re)) := by
  let a := min δ (1/2) / 2
  have pa : 0 < a := by unfold a; positivity
  let t := 2*a/(a^2+1)
  have pt : 0 < t := by unfold t; positivity
  have le : t ≤ min δ (1/2) := by
    have h : t ≤ 2*a := div_le_self (by positivity) (by nlinarith)
    exact h.trans_eq (by unfold a; ring)
  have ht := (le_min_iff.mp le).2
  refine ⟨t,pt,ht,(le_min_iff.mp le).1,?_⟩
  apply H.equal (((hp (log a/2)).scale 2).add (H.const (-log (a^2+1))))
  intro z hz
  have h : 0 < 1-t*z.re := by nlinarith [(abs_le.mp (re_le hz)).2]
  have eq : ‖(a:ℂ)-z‖^2 = (a^2+1)*(1-t*z.re) := by
    have u := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at u
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
    unfold t
    field_simp
    nlinarith
  have q := congrArg log eq
  rw [log_pow,log_mul (by positivity) h.ne'] at q
  norm_num at q
  rw [potential,show 2*(log a/2) = log a by ring,exp_log pa]
  linarith

theorem moments (H : Supported s) (hp : ∀ h, Stable s (potential h)) (n : ℕ) :
    Stable s (fun z => z.re ^ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using H.const 1
    | succ k =>
      apply H.approx
      intro ε he
      let D := (k:ℝ)+1
      have d : 0 < D := by unfold D; positivity
      obtain ⟨t,pt,ht,le,a⟩ := small_log H hp (ε/(2*D)) (by positivity)
      let P (i : ℕ) (z : ℂ) := (t*z.re)^(i+1)/((i:ℝ)+1)
      have p : Stable s (fun z => ∑ i ∈ range k, P i z) := by
        apply stable_sum
        intro i hi
        have u := (ih (i+1) (by have := mem_range.mp hi; omega)).scale
          (t^(i+1)/((i:ℝ)+1))
        apply H.equal u
        intro z _
        unfold P
        rw [mul_pow]
        ring
      let c := D / t^(k+1)
      have pc : 0 < c := by unfold c; positivity
      refine ⟨_,(p.add a).scale (-c),fun z hz => ?_⟩
      have h : |t*z.re| ≤ t := by
        rw [abs_mul,abs_of_pos pt]
        exact mul_le_of_le_one_right pt.le (re_le hz)
      have er := abs_log_sub_add_sum_range_le (show |t*z.re| < 1 by linarith) (k+1)
      rw [sum_range_succ] at er
      have e : |(∑ i ∈ range k, P i z) + P k z + log (1-t*z.re)| ≤ 2*t^(k+1+1) := by
        apply er.trans
        rw [div_le_iff₀ (by linarith : 0 < 1-|t*z.re|)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
          (by nlinarith [show 0 < t^(k+1+1) by positivity])
      have eq : c*P k z = z.re^(k+1) := by
        unfold c P D
        rw [mul_pow]
        field_simp
      rw [← eq,show -c*((∑ i ∈ range k, P i z) + log (1-t*z.re))-c*P k z =
          -c*((∑ i ∈ range k, P i z)+P k z+log (1-t*z.re)) by ring,
        abs_mul,abs_neg,abs_of_pos pc]
      apply (mul_le_mul_of_nonneg_left e pc.le).trans
      rw [show c*(2*t^(k+1+1)) = t*(2*D) by unfold c; rw [pow_succ t (k+1)]; field_simp]
      exact (le_div_iff₀ (by positivity)).mp le

theorem projected (H : Supported s) (hp : ∀ h, Stable s (potential h))
    (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc (-1) 1)) :
    Stable s (fun z => u z.re) := by
  apply H.approx
  intro ε he
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ u hu ε he
  refine ⟨fun z => p.eval z.re,?_,fun z hz => (hp' _ (abs_le.mp (re_le hz))).le⟩
  simp_rw [Polynomial.eval_eq_sum_range]
  exact stable_sum (fun i z => p.coeff i * z.re ^ i) _
    (fun i _ => (moments H hp i).scale _)

end IsingGraphCovers.Circle
