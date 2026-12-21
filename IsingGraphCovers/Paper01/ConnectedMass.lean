module
public import IsingGraphCovers.Paper01.OneSheet
public import IsingGraphCovers.Paper01.UniformMoment
public import IsingGraphCovers.Paper01.OrbitIdentity

/-! A single cyclic coordinate gives the 1/m bound for connected mass. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

variable {D : Type} [Fintype D] [DecidableEq D]

def cyclic (m : ℕ) : Wiring Unit m := fun _ => finRotate m

theorem cyclic_single (hm : 0 < m) : Single (cyclic m) := by
  cases m with
  | zero => contradiction
  | succ n =>
    refine ⟨hm,fun P h i j => ?_⟩
    have e (a : Fin (n+1)) : P a ↔ P 0 := by
      induction a using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have he : cyclic (n+1) () k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [← he,h () k.castSucc,ih]
    exact fun hi => (e j).mpr ((e i).mp hi)

theorem connected_count (e : D) (hm : 0 < m) :
    (m.factorial)^Fintype.card D ≤ (transitive D m).card * m := by
  let A := orbit (cyclic m)
  let U := (Finset.univ : Finset (Wiring D m))
  let B := (Finset.univ : Finset (Equiv.Perm (Fin m)))
  let F := fun p : Wiring D m × Wiring Unit m => (Function.update p.1 e (p.2 ()),p.1 e)
  have bd : (U ×ˢ A).card ≤ (transitive D m ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn F
    · intro p hp
      have h := (Finset.mem_product.mp hp).2
      obtain ⟨g,hg⟩ := mem_orbit.mp h
      have hs : Single p.2 := hg ▸ renamed_single (cyclic_single hm) g
      refine Finset.mem_product.mpr ⟨(Finset.mem_filter_univ _).mpr ⟨hm,?_⟩,Finset.mem_univ _⟩
      intro P hP
      exact hs.2 P (fun _ i => by simpa [F] using hP e i)
    intro p _ q _ eq
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    apply Prod.ext
    · funext d
      by_cases he : d = e
      · subst d
        exact y
      simpa [F,he] using congrFun x d
    funext a
    cases a
    simpa [F] using congrFun x e
  simp only [U,B,Finset.card_product,Finset.card_univ,Wiring.count,Fintype.card_perm,
    Fintype.card_fin] at bd
  have fac : m.factorial ≤ A.card * m := (orbit_card (cyclic m)).symm.le.trans
    (Nat.mul_le_mul_left _ (deck_bound (cyclic_single hm)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos m)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ fac
    _ = _ := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right m bd
    _ = _ := by ring

variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (T : RootedTree G) {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

theorem indicator_aligned (J : E → ℝ) (h : V → ℝ) (pB : ℝ) (q : ℝ) :
    indicatorMoment J h pB G m q = mean (transitive (Chord T) m)
      (fun u => exp (q * excessSum T J h pB m u)) := by
  rw [indicatorMoment,align_invariant T _ (by intro w g; simp only
    [connected_relabel,Graph.coverZ_relabel])]
  unfold mean transitive
  rw [Finset.sum_filter]
  simp only [connected_tuple,excessSum]

theorem indicator_lower (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (H : Strict G J h pB) (hm : 0 < m) {q : ℝ} (hq : 0 ≤ q) :
    1 / (m:ℝ) ≤ indicatorMoment J h pB G m q := by
  obtain ⟨T⟩ := Graph.tree_of_rank hc hr
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Chord T) by rw [chords T hc]; omega)
  rw [indicator_aligned T]
  refine le_trans (b := mean (transitive (Chord T) m) (fun _ => 1)) ?_
    (mean_mono _ fun w hw => one_le_exp_iff.mpr
      (mul_nonneg hq (positive T H w (Finset.mem_filter.mp hw).2).le))
  simp only [mean,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_div_iff₀ (by positivity) (denom_pos ..),one_mul,denom]
  exact_mod_cast connected_count e hm

end IsingGraphCovers.Orbits
