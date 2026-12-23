module
public import IsingGraphCovers.Paper04.DiamondLimit

/-! Disjoint copies give multiplicative lower bounds for the even-subgraph sum. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Circuit Restricted Finset
variable {J t : ℝ} {m : ℕ} {w : Wiring E m} {ι : Type}

theorem pack (a : ι → SetOf m) (s : Finset ι) (c : ℝ)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Apart w (a i) (a j))
    (unit : ∀ i ∈ s, part (base.lift w) (a i) t = exp c) :
    part (base.lift w) (s.biUnion a) t = exp (s.card*c) := by
  induction s using Finset.induction_on with
  | empty => simp [Restricted.empty]
  | @insert i s hi ih =>
    have dis : Apart w (a i) (s.biUnion a) := by
      have h (j) (hj : j ∈ s) := apart i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (by rintro rfl; contradiction)
      clear ih apart unit
      induction s using Finset.induction_on with
      | empty => simp [Apart,vertices]
      | @insert j s hj ih =>
        rw [Apart,biUnion_insert,vUnion,disjoint_union_right]
        exact ⟨h j (mem_insert_self ..),ih (fun he => hi (mem_insert_of_mem he))
          (fun k hk => h k (mem_insert_of_mem hk))⟩
    rw [biUnion_insert,Restricted.mul _ dis,unit i (mem_insert_self ..),ih
      (fun j hj k hk => apart j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => unit j (mem_insert_of_mem hj)),card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,← exp_add]
    ring_nf

theorem Law.gas (H : Law J) (w : Wiring E m) :
    Circuit.gas (base.lift w) (tanh J) = exp (base.gain (couplings J) 0 (P J) w) := by
  have e : P J = treePressure base J := by rw [H.pressure]; norm_num [treePressure]
  rw [e,← factor_cover]

namespace Diamond

abbrev Mark (m : ℕ) := E × (V → Fin m)
def shape (i : E) : Edges := univ.erase i
def marksIn (w : Wiring E m) := univ.filter fun p : Mark m => Fits w p.2 (shape p.1)
def profile (w : Wiring E m) (i : E) := ((marksIn w).filter fun p => p.1 = i).card

theorem count_eq (w : Wiring E m) : count (profile w) = (marksIn w).card := by
  simpa [count,profile] using card_eq_sum_card_fiberwise
    (s := marksIn w) (t := univ) (f := fun p => p.1) (fun _ _ => mem_univ _)
    |>.symm

set_option maxHeartbeats 4000000 in
private theorem common : ∀ i j : E, ∀ S : Finset V,
    compatible (shape i) (shape j) S → S.Nonempty → S = univ := by
  unfold compatible
  decide

theorem unique (hn : ¬ base.HasSheet w) {p q : Mark m} (hp : p ∈ marksIn w)
    (hq : q ∈ marksIn w) (ha : (agree p.2 q.2).Nonempty) : p = q := by
  have a := (mem_filter.mp hp).2
  have b := (mem_filter.mp hq).2
  have h : compatible (shape p.1) (shape q.1) (agree p.2 q.2) := by
    intro e he
    obtain ⟨x,y⟩ := mem_inter.mp he
    simp only [agree,mem_filter,mem_univ,true_and,← a _ x,← b _ y,Equiv.apply_eq_iff_eq]
  have eq : p.2 = q.2 := funext fun i =>
    (mem_filter.mp (show i ∈ agree p.2 q.2 by rw [common _ _ _ h ha]; exact mem_univ i)).2
  refine Prod.ext (by_contra fun ne => hn ⟨p.2,fun i => ?_⟩) eq
  by_cases e : i = p.1
  · rw [eq]
    exact b _ (mem_erase.mpr ⟨e ▸ ne,mem_univ _⟩)
  exact a _ (mem_erase.mpr ⟨e,mem_univ _⟩)

theorem budget (hn : ¬ base.HasSheet w) : count (profile w) ≤ m := by
  rw [count_eq]
  apply le_trans (b := (univ : Finset (Fin m)).card) _ (by simp)
  apply card_le_card_of_injOn (fun p => p.2 0) (fun _ _ => mem_univ _)
  exact fun _ hp _ hq e => unique hn hp hq ⟨0,mem_filter.mpr ⟨mem_univ _,e⟩⟩

abbrev value (J : ℝ) := aDia (tanh J)

theorem floor (H : Law J) (ht : 0 < tanh J) (hn : ¬ base.HasSheet w) :
    value J * count (profile w) ≤ base.gain (couplings J) 0 (P J) w := by
  let a := fun p : Mark m => copySet p.2 (shape p.1)
  have e : part (base.lift w) ((marksIn w).biUnion a) (tanh J) =
      exp ((marksIn w).card * value J) := by
    apply pack
    · intro p hp q hq ne
      by_contra touch
      obtain ⟨_,i,_,hi⟩ := contact (mem_filter.mp hp).2 (mem_filter.mp hq).2 touch
      exact ne (unique hn hp hq ⟨i,hi⟩)
    intro p hp
    have h : shape p.1 ∈ pieces := mem_union_right _ (mem_image.mpr ⟨p.1,mem_univ _,rfl⟩)
    have k : ∀ i, marks (shape i) = 2 := by decide
    rw [show a p = copySet p.2 (shape p.1) from rfl,((mem_filter.mp hp).2 : Fits w p.2 (shape p.1)).part,
      polynomial h,k,value,aDia,exp_log (by positivity)]
    norm_num
  have h := lower (base.lift w) ((marksIn w).biUnion a) ht.le
  rw [e,H.gas,exp_le_exp,mul_comm] at h
  rwa [count_eq]

end Diamond
end IsingGraphCovers.Tetrahedron
