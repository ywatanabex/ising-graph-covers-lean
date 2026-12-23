module
public import IsingGraphCovers.Paper03.TestLimits
public import IsingGraphCovers.Paper03.CircleTheorem
public import IsingGraphCovers.Common.TreeGauge

/-! Weak zero statistics for rank one. The circle and the convergence
of connected-cover statistics are derived in this library. -/
@[expose] public noncomputable section
namespace IsingGraphCovers
open Real Polynomial Filter Topology
open scoped Classical ComplexConjugate
namespace Circle

theorem weak {s : ℕ → Multiset ℂ} (H : Supported s)
    (hc : ∀ n, (s n).map (conj : ℂ → ℂ) = s n)
    (hp : ∀ h, Stable s (Cycles.potential h)) (f : ℂ → ℝ) (hf : Continuous f) :
    Stable s f := by
  let p (x : ℝ) : ℂ := x + (↑(√(1-x^2)) : ℂ)*Complex.I
  let u (x : ℝ) := (f (p x) + f (conj (p x))) / 2
  have hu : Continuous u := by unfold u p; fun_prop
  have on (z : ℂ) (hz : ‖z‖ = 1) : u z.re = (f z + f (conj z))/2 := by
    have a := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at a
    have b : √(1-z.re^2) = |z.im| := by
      rw [show 1-z.re^2 = z.im^2 by nlinarith,sqrt_sq_eq_abs]
    by_cases e : 0 ≤ z.im
    · have q : p z.re = z := by
        apply Complex.ext <;> simp [p,b,abs_of_nonneg e]
      unfold u
      rw [q]
    have q : p z.re = conj z := by
      apply Complex.ext <;> simp [p,b,abs_of_neg (not_le.mp e)]
    unfold u
    rw [q,starRingEnd_self_apply,add_comm]
  obtain ⟨a,ha⟩ := projected H hp u hu.continuousOn
  refine ⟨a,ha.congr fun n => ?_⟩
  have e : ((s n).map fun z => f (conj z)) = (s n).map f := by
    rw [← Function.comp_def,← Multiset.map_map,hc]
  rw [avg,avg,Multiset.map_congr rfl (fun z hz => on z (H.circle n z hz)),
    Multiset.sum_map_div,Multiset.sum_map_add,e]
  ring

end Circle

theorem Graph.conj_zeros {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (J : E → ℝ) : (G.fieldZeros J).map (conj : ℂ → ℂ) = G.fieldZeros J := by
  have he : (G.activity J).map (conj : ℂ →+* ℂ) = G.activity J := by
    simp only [Graph.activity,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,Complex.conj_ofReal]
  rw [Graph.fieldZeros,roots_map_of_injective_of_card_eq_natDegree
    (RingHom.injective (conj : ℂ →+* ℂ)) IsAlgClosed.card_roots_eq_natDegree,he]

namespace Cycles
open Faces Residual Circle
variable {V E : Type} {G : Graph V E} (T : RootedTree G)
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (J : E → ℝ)

def continuousTests (f : C(ℂ,ℝ)) (z : ℂ) := f z

/-- Theorem A with all continuous real tests on the complex plane.
The sole zero-location premise is the classical circle conclusion for
the cyclic covers. The bounds concern the original uniform wiring law. -/
theorem weak_ldp (hc : G.support.Connected) (hr : G.cycleRank = 1)
    (circle : ∀ j, 0 < j → ∀ z ∈ (poly T J (singleCycle j)).roots, ‖z‖ = 1) :
    ∃ b, Tendsto (tests T J continuousTests) atTop (𝓝 b) ∧
      LDP (mixture (tests T J continuousTests) b) ∧
    ∀ (n : ℕ), 0 < n → ∀ U : Set (C(ℂ,ℝ) → ℝ),
      mean Finset.univ (fun w : Wiring E n =>
        if (fun i => fieldTest G J w (continuousTests i)) ∈ U then 1 else 0) =
        prob n (mixture (tests T J continuousTests) b) U := by
  let s (j : ℕ) := (poly T J (singleCycle j)).roots
  have card (j) : (s j).card = Fintype.card V*j := by
    unfold s poly
    rw [IsAlgClosed.card_roots_eq_natDegree,Graph.activity_degree,Fintype.card_prod,Fintype.card_fin]
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  have H : Supported s := by
    constructor
    · filter_upwards [eventually_gt_atTop 0] with j hj
      rw [card]
      positivity
    intro j z hz
    by_cases h : j = 0
    · have h' : 0 < (s j).card := Multiset.card_pos.mpr (by intro e; simp [e] at hz)
      simp [card,h] at h'
    exact circle j (Nat.pos_of_ne_zero h) z hz
  have conjS (j : ℕ) : (s j).map (conj : ℂ → ℂ) = s j := by
    unfold s poly
    exact Graph.conj_zeros _ _
  obtain ⟨u,hu⟩ := potential_limit T J hc hr
  have hp (h : ℝ) : Stable s (potential h) := by
    refine ⟨u h,(tendsto_pi_nhds.mp hu h).congr fun j => ?_⟩
    rw [tests,rootsTest,avg,card]
  have out (f : C(ℂ,ℝ)) := weak H conjS hp f f.continuous
  unfold Stable at out
  choose b hb using out
  suffices ht : Tendsto (tests T J continuousTests) atTop (𝓝 b) from
    ⟨b,ht,theoremA T J hc hr continuousTests ht⟩
  apply tendsto_pi_nhds.mpr
  intro f
  apply (hb f).congr
  intro j
  rw [avg,card]
  rfl

/-- Part III, Theorem A. The product topology records weak convergence
against all continuous real tests on the common compact support. -/
theorem main (hc : G.support.Connected) (hr : G.cycleRank = 1) (hJ : ∀ e, 0 ≤ J e) :
    ∃ (T : RootedTree G) (b : C(ℂ,ℝ) → ℝ),
      Tendsto (tests T J continuousTests) atTop (𝓝 b) ∧
      LDP (mixture (tests T J continuousTests) b) ∧
      ∀ (n : ℕ), 0 < n → ∀ U : Set (C(ℂ,ℝ) → ℝ),
        mean Finset.univ (fun w : Wiring E n =>
          if (fun i => fieldTest G J w (continuousTests i)) ∈ U then 1 else 0) =
          prob n (mixture (tests T J continuousTests) b) U := by
  have hv := Fintype.card_pos_iff.mpr hc.nonempty
  have e : 0 < Fintype.card E := by
    unfold Graph.cycleRank Graph.components at hr
    rw [SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr
    omega
  have : Nonempty E := Fintype.card_pos_iff.mp e
  let T := TreeGauge.bfsTree G hc (Classical.choice hc.nonempty)
  refine ⟨T,weak_ldp T J hc hr ?_⟩
  intro j _ z hz
  exact Disk.lee_yang (G.lift (liftTuple T (fun _ => singleCycle j)))
    (fun a => J a.1) (fun a => hJ a.1) hz

end Cycles
end IsingGraphCovers
