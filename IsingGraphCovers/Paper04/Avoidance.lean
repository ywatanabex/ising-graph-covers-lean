module
public import IsingGraphCovers.Paper04.Matchings

/-! Completing a prescribed matching while avoiding two forbidden bijections. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.FourFaces
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)
variable {m k : ℕ}

def ok (f g p : Perm m) (i : Fin m) := p i ≠ f i ∧ p i ≠ g i

def options (f g p : Perm m) (S : Finset (Fin m)) :=
  univ.filter fun u : Perm m => (∀ i ∉ S, u i = p i) ∧ ∀ i ∈ S, ok f g u i

theorem feasible (f g p : Perm m) (S : Finset (Fin m)) (hs : 5 ≤ S.card) :
    (options f g p S).Nonempty := by
  let A := univ.filter fun u : Perm m => ∀ i ∉ S, u i = p i
  let good := fun u => S.filter (ok f g u)
  obtain ⟨u,hu,best⟩ := exists_max_image A (fun u => (good u).card)
    ⟨p,(mem_filter_univ _).mpr (fun _ _ => rfl)⟩
  refine ⟨u,(mem_filter_univ _).mpr ⟨(mem_filter.mp hu).2,?_⟩⟩
  intro i hi
  by_contra bad
  let B : Finset (Fin m) := {u.symm (f i),u.symm (g i),f.symm (u i),g.symm (u i)}
  have small : B.card ≤ 4 := by
    unfold B
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  obtain ⟨j,hj⟩ := not_subset.mp (show ¬ S ⊆ B from fun h => (show B.card < S.card by omega).not_ge (card_le_card h))
  obtain ⟨js,hj⟩ := hj
  simp only [B,mem_insert,mem_singleton,not_or,Equiv.eq_symm_apply] at hj
  let v := (Equiv.swap i j).trans u
  have same (x) (xi : x ≠ i) (xj : x ≠ j) : v x = u x := by
    simp [v,Equiv.swap_apply_of_ne_of_ne xi xj]
  have hv : v ∈ A := by
    refine (mem_filter_univ _).mpr (fun x hx => ?_)
    rw [same x (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
    exact (mem_filter.mp hu).2 _ hx
  have vi : ok f g v i := by simpa [ok,v] using And.intro hj.1 hj.2.1
  have vj : ok f g v j := by simpa [ok,v] using And.intro (Ne.symm hj.2.2.1) (Ne.symm hj.2.2.2)
  have inc : good u ⊂ good v := by
    refine ⟨?_,fun h => bad (mem_filter.mp (h (mem_filter.mpr ⟨hi,vi⟩))).2⟩
    intro x hx
    obtain ⟨xs,xg⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xs,?_⟩
    by_cases xi : x = i
    · exact xi.symm ▸ vi
    by_cases xj : x = j
    · exact xj.symm ▸ vj
    unfold ok
    rw [same x xi xj]
    exact xg
  exact (card_lt_card inc).not_ge (best v hv)

theorem options_count (f g p : Perm m) (S : Finset (Fin m)) (hs : 5 ≤ S.card) :
    (S.card-4).factorial ≤ (options f g p S).card := by
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    by_cases base : S.card = 5
    · rw [base]
      exact card_pos.mpr (feasible f g p S hs)
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
    let B : Finset (Fin m) := {p.symm (f i),p.symm (g i)}
    let U := S \ B
    let Q := fun j => (Equiv.swap i j).trans p
    let C := fun j => options f g (Q j) (S.erase i)
    have fixed (j) (u) (h : u ∈ C j) : u i = p j := by
      rw [(mem_filter.mp h).2.1 i (notMem_erase _ _)]
      simp [Q]
    have sub : U.biUnion C ⊆ options f g p S := by
      intro u hu
      obtain ⟨j,hj,uj⟩ := mem_biUnion.mp hu
      obtain ⟨js,h⟩ := mem_sdiff.mp hj
      refine (mem_filter_univ _).mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
      · rw [(mem_filter.mp uj).2.1 x (fun k => hx (mem_erase.mp k).2)]
        have xi : x ≠ i := by rintro rfl; contradiction
        have xj : x ≠ j := by rintro rfl; contradiction
        simp [Q,Equiv.swap_apply_of_ne_of_ne xi xj]
      by_cases e : x = i
      · subst x
        simp only [B,mem_insert,mem_singleton,not_or,Equiv.eq_symm_apply] at h
        simpa only [ok,fixed _ _ uj] using h
      exact (mem_filter.mp uj).2.2 x (mem_erase.mpr ⟨e,hx⟩)
    have dis : (U : Set (Fin m)).PairwiseDisjoint C := by
      intro j _ l _ h
      exact disjoint_left.mpr (fun u hu ku => h (p.injective ((fixed j u hu).symm.trans (fixed l u ku))))
    have size := card_erase_of_mem hi
    have enough : S.card-4 ≤ U.card := by
      have b : B.card ≤ 2 := (card_insert_le ..).trans (by simp)
      have e : S.card - B.card ≤ U.card := le_card_sdiff ..
      omega
    refine le_trans ?_ (card_le_card sub)
    rw [card_biUnion dis,show S.card-4 = (S.erase i).card-4+1 by omega,Nat.factorial_succ]
    apply le_trans (b := ∑ _ ∈ U, ((S.erase i).card-4).factorial)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    exact sum_le_sum fun j _ => ih _ (erase_ssubset hi) (Q j) (by omega)

end IsingGraphCovers.Tetrahedron.FourFaces
