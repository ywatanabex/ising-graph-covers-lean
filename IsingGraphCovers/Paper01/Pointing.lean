module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import IsingGraphCovers.Paper01.SheetBlocks

/-! Pointed components, with the factorial normalization for labelled sheets. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical


variable {D : Type} [Fintype D] [DecidableEq D] {m d k : ℕ}

def transitive (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :=
  Finset.univ.filter (Single (D := D) (m := m))

def Splits (f : ∀ m, Wiring D m → ℝ) : Prop :=
  ∀ {m d k} {S : Finset (Fin m)} (l : Fin d ≃ S) (r : Fin k ≃ {i // i ∉ S})
    (u : Wiring D d) (v : Wiring D k), f m (join l r u v) = f d u * f k v

def allSum (f : ∀ m, Wiring D m → ℝ) (m : ℕ) := ∑ w, f m w
def connSum (f : ∀ m, Wiring D m → ℝ) (m : ℕ) := ∑ w ∈ transitive D m, f m w

variable {f : ∀ m, Wiring D m → ℝ}

theorem Splits.component (h : Splits f) {S : Finset (Fin m)} (hd : S.card = d) :
    (∑ w : Wiring D m with Block w S, f m w) = connSum f d * allSum f (m-d) := by
  let l := (Fintype.equivFinOfCardEq (show Fintype.card S = d by simpa using hd)).symm
  let r : Fin (m-d) ≃ {i // i ∉ S} := (Fintype.equivFinOfCardEq
    (by rw [Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_fin,hd])).symm
  symm
  rw [connSum,allSum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product _ _ (fun x : Wiring D d × Wiring D (m-d) => f d x.1 * f _ x.2)]
  refine Finset.sum_bij (fun p _ => join l r p.1 p.2) ?_ ?_ ?_ (fun p _ => (h ..).symm)
  · intro p hp
    exact (Finset.mem_filter_univ _).mpr ((block_join ..).mpr
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
  · intro p _ q _ e
    exact Prod.ext (join_inj l r e).1 (join_inj l r e).2
  intro w hw
  have hb := (Finset.mem_filter.mp hw).2
  obtain ⟨u,v,rfl⟩ := decompose l r hb.2.1
  exact ⟨(u,v),Finset.mem_product.mpr
    ⟨(Finset.mem_filter_univ _).mpr ((block_join ..).mp hb),Finset.mem_univ _⟩,rfl⟩

theorem Splits.mark (h : Splits f) (m : ℕ) :
    (m:ℝ) * allSum f m =
      ∑ d ∈ Finset.range (m+1), (m.choose d:ℝ) * (d * (connSum f d * allSum f (m-d))) := by
  let g (S : Finset (Fin m)) := (S.card:ℝ) * ∑ w : Wiring D m with Block w S, f m w
  have step : ∑ S, g S = (m:ℝ) * allSum f m := by
    simp only [g,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm,allSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← sum_block w,Finset.sum_mul]
    simp only [ite_mul,zero_mul]
  rw [← step,← Finset.powerset_univ,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : ∀ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin m)),
      g S = d * (connSum f d * allSum f (m-d)) := by
    intro S hS
    have hd := (Finset.mem_powersetCard.mp hS).2
    unfold g
    rw [h.component hd,hd]
  rw [Finset.sum_congr rfl e,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem Splits.point (h : Splits f) (m : ℕ) :
    (m:ℝ) * (allSum f m / m.factorial) =
      ∑ j ∈ Finset.range m, ((m-j:ℕ):ℝ) * (connSum f (m-j) / (m-j).factorial) *
        (allSum f j / j.factorial) := by
  rw [← mul_div_assoc,h.mark,Finset.sum_div,← Finset.sum_range_reflect,Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,zero_div,add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have le := (Finset.mem_range.mp hj).le
  have fac : (m.choose j:ℝ) * j.factorial * (m-j).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  rw [Nat.sub_sub_self le,Nat.choose_symm le]
  have hm : 0 < (m.factorial:ℝ) := by positivity
  have hj' : 0 < (j.factorial:ℝ) := by positivity
  have hd : 0 < ((m-j).factorial:ℝ) := by positivity
  field_simp
  linear_combination (↑(m-j:ℕ) * connSum f (m-j) * allSum f j) * fac

end IsingGraphCovers.Orbits
