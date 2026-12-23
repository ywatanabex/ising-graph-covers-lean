module
public import IsingGraphCovers.Paper04.PermitCount

/-! The exact sum of the single-piece activities and the sparse prescription bound. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ} [NeZero m] {s : Finset (Item m)} {w : Wiring E m} {r t q : ℝ}

def activity (m : ℕ) (t q r : ℝ) (p : Item m) :=
  (r/m)^p.1.card * exp (q*fee t p.1)

def intensity (m : ℕ) (t q r : ℝ) :=
  4*r^3*exp (q*aTri t) + 6*r^5*exp (q*aDia t)/m

theorem total_activity (m : ℕ) [NeZero m] (t q r : ℝ) :
    ∑ p ∈ catalogue m, activity m t q r p = intensity m t q r := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have inj (A : Edges) : Function.Injective (entry (m := m) A) := by
    intro f g e
    funext i
    simpa [entry,i.property] using congrFun (congrArg Prod.snd e) i.val
  have dis : (pieces : Set Edges).PairwiseDisjoint
      (fun A => univ.image (entry (m := m) A)) := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    intro p ha hb
    obtain ⟨_,_,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,e⟩ := mem_image.mp hb
    exact ne (congrArg Prod.fst e.symm)
  let vals := fun A : Edges => (m:ℝ)^(vertices base A).card *
    ((r/m)^A.card * exp (q*fee t A))
  have inner (A : Edges) :
      ∑ p ∈ univ.image (entry (m := m) A), activity m t q r p = vals A := by
    rw [sum_image (inj A).injOn]
    simp [activity,entry,vals]
  have a (A) (ha : A ∈ faces) : vals A = r^3*exp (q*aTri t) := by
    obtain ⟨_,l,v⟩ := (details A (mem_union_left diamonds ha)).resolve_right (fun h => h.1 ha)
    unfold vals
    rw [l,v,fee,ite_eq_left ha]
    field_simp
  have b (A) (ha : A ∈ diamonds) : vals A = r^5*exp (q*aDia t)/m := by
    have na : A ∉ faces := disjoint_right.mp (show Disjoint faces diamonds by decide) ha
    obtain ⟨_,l,v⟩ := (details A (mem_union_right faces ha)).resolve_left (fun h => na h.1)
    unfold vals
    rw [l,v,fee,ite_eq_right na]
    field_simp
  rw [catalogue,sum_biUnion dis,sum_congr rfl (fun A _ => inner A),pieces,
    sum_union (by decide : Disjoint faces diamonds),sum_congr rfl a,sum_congr rfl b,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,show faces.card = 4 by decide,
    show diamonds.card = 6 by decide,intensity]
  push_cast
  ring

theorem sum_bound (m : ℕ) [NeZero m] (t q : ℝ) (hr : 0 < r) :
    ∑ s ∈ (catalogue m).powerset, ∏ p ∈ s, activity m t q r p ≤ exp (intensity m t q r) := by
  rw [← prod_one_add,← total_activity,exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => by unfold activity; positivity)
  exact fun p _ => by rw [add_comm]; exact add_one_le_exp _

theorem price (v : Valid w t s) (hr : 0 < r) (sl : (m:ℝ)/r ≤ m-s.card) (q : ℝ) :
    (↑(permits s).card:ℝ) * exp (q*charge t s) ≤
      (Fintype.card (Wiring E m):ℝ) * ∏ p ∈ s, activity m t q r p := by
  have cnt : (region s).card = ∑ p ∈ s, p.1.card := by
    rw [region,card_biUnion v.2.2.1]
    apply sum_congr rfl
    intro p _
    exact card_image_of_injective _ (copy_inj _)
  refine (mul_le_mul_of_nonneg_right (permit_price v.2.1 hr sl) (exp_pos _).le).trans ?_
  simp only [activity,prod_mul_distrib,prod_pow_eq_pow_sum,cnt,charge,mul_sum,exp_sum,mul_assoc,le_refl]

end IsingGraphCovers.Tetrahedron.Inventory
