module
public import IsingGraphCovers.Paper04.Catalogue

/-! A finite upper bound on the number of wirings satisfying disjoint prescriptions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Inventory
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits Hidden Circuit Restricted

variable {m : ℕ} {s : Finset (Item m)} {w : Wiring E m} {r : ℝ}

theorem unchanged (hw : w ∈ permits s) (S : SetOf m) (ds : Disjoint (region s) S)
    (u : Wiring E m) (hu : Agree S w u) : u ∈ permits s := by
  apply (mem_filter_univ _).mpr
  intro p hp e he
  have h : copyEdge p.2 e ∈ region s :=
    mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ he⟩
  rw [hu _ _ (disjoint_left.mp ds h)]
  exact (mem_filter.mp hw).2 p hp e he

theorem permits_card (hw : w ∈ permits s) :
    (permits s).card ≤ ∏ e, (m-(slice (region s) e).card).factorial := by
  let a (e : E) := fun i : ↥(slice (region s) e) => i.val
  let b (e : E) := fun i : ↥(slice (region s) e) => w e i.val
  have c := Diamond.constraint_count a b (fun _ => Subtype.val_injective)
    (fun e => (w e).injective.comp Subtype.val_injective)
  simp only [Fintype.card_coe] at c
  rw [← c]
  apply card_le_card
  intro u hu
  apply Fintype.mem_piFinset.mpr
  intro e
  apply (mem_filter_univ _).mpr
  intro i
  change u e i.val = w e i.val
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp (show (e,i.val) ∈ region s by simpa [slice] using i.property)
  obtain ⟨f,hf,eq⟩ := mem_image.mp h
  have fe : f = e := congrArg Prod.fst eq
  subst f
  rw [← (show p.2 (base.src e) = i.val from congrArg Prod.snd eq),
    (mem_filter.mp hu).2 p hp e hf,(mem_filter.mp hw).2 p hp e hf]

theorem sparsity (s : Finset (Item m)) (e : E) :
    (slice (region s) e).card ≤ s.card := by
  refine le_trans ?_ (card_image_le (s := s) (f := fun p : Item m => p.2 (base.src e)))
  apply card_le_card
  intro i hi
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp (show (e,i) ∈ region s by simpa [slice] using hi)
  obtain ⟨f,_,eq⟩ := mem_image.mp h
  have fe : f = e := congrArg Prod.fst eq
  subst f
  exact mem_image.mpr ⟨p,hp,congrArg Prod.snd eq⟩

theorem row_price (m l : ℕ) [NeZero m] (hl : l ≤ m) (hr : 0 < r) (sl : (m:ℝ)/r ≤ m-l) :
    ((m-l).factorial:ℝ) ≤ (m.factorial:ℝ)*(r/m)^l := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [← inv_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h : ((m:ℝ)/r)^l ≤ m.descFactorial l := by
    apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_sub_le_descFactorial m l))
    rw [Nat.cast_pow,Nat.cast_sub (by omega)]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  exact_mod_cast (Nat.factorial_mul_descFactorial hl).le

theorem permit_price [NeZero m] (hw : w ∈ permits s) (hr : 0 < r)
    (sl : (m:ℝ)/r ≤ m-s.card) :
    ((permits s).card:ℝ) ≤ (Fintype.card (Wiring E m):ℝ) * (r/m)^(region s).card := by
  have bound (e : E) : (slice (region s) e).card ≤ m :=
    by simpa using (slice (region s) e).card_le_univ
  have small (e : E) := Nat.cast_le (α := ℝ) |>.mpr (sparsity s e)
  have row (e : E) := row_price m _ (bound e) hr
    (sl.trans (sub_le_sub_left (small e) _))
  refine (Nat.cast_le.mpr (permits_card hw)).trans ?_
  rw [Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun e _ => row e)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,sum_slice,Wiring.count,Nat.cast_pow]

end IsingGraphCovers.Tetrahedron.Inventory
