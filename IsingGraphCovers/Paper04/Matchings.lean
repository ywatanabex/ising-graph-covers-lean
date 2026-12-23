module
public import Mathlib.Data.Fintype.CardEmbedding
public import IsingGraphCovers.Paper04.Prescription

/-! Counting independent permutations subject to partial matching constraints. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Residual
variable {m : ℕ}

/-- An injection on a finite set of sources can be completed arbitrarily
on the unmatched complement. -/
theorem matching_count {ι : Type} [Fintype ι] (a b : ι → Fin m)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    (univ.filter fun p : Equiv.Perm (Fin m) => ∀ j, p (a j) = b j).card =
      (m-Fintype.card ι).factorial := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  let S := univ.image a
  have f := fixed_card Unit S
  rw [Fintype.card_unit,pow_one,show S.card = Fintype.card ι by
    rw [show S = _ from rfl,card_image_of_injective _ ha,card_univ]] at f
  rw [← f]
  symm
  apply card_bij (fun w _ => σ * w ())
  · intro w hw
    apply (mem_filter_univ _).mpr
    intro j
    have k := (mem_fixed ..).mp ((mem_filter.mp hw).2
      (show a j ∈ S from mem_image.mpr ⟨j,mem_univ _,rfl⟩)) ()
    rw [Equiv.Perm.mul_apply,k,hσ]
  · exact fun _ _ _ _ h => funext fun () => mul_left_cancel h
  intro p hp
  refine ⟨fun _ => σ⁻¹ * p,(mem_filter_univ _).mpr ?_,mul_inv_cancel_left _ _⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  apply (mem_fixed ..).mpr
  intro _
  rw [Equiv.Perm.mul_apply,(mem_filter.mp hp).2 j,← hσ]
  exact σ.symm_apply_apply _

def constraints {ι : E → Type} [∀ e, Fintype (ι e)] (a b : (e : E) → ι e → Fin m) :=
  Fintype.piFinset fun e => univ.filter fun p : Equiv.Perm (Fin m) => ∀ j, p (a e j) = b e j

theorem constraint_count {ι : E → Type} [∀ e, Fintype (ι e)] (a b : (e : E) → ι e → Fin m)
    (ha : ∀ e, Function.Injective (a e)) (hb : ∀ e, Function.Injective (b e)) :
    (constraints a b).card = ∏ e, (m-Fintype.card (ι e)).factorial := by
  rw [constraints,Fintype.card_piFinset]
  exact prod_congr rfl fun e _ => matching_count _ _ (ha e) (hb e)

abbrev Index (d : E → ℕ) := Σ e, Fin (d e)
abbrev Placement (m : ℕ) (d : E → ℕ) := V → (Index d ↪ Fin m)
abbrev Used (d : E → ℕ) (e : E) := {j : Index d // j.1 ≠ e}
variable {d : E → ℕ}

theorem index_card (d : E → ℕ) : Fintype.card (Index d) = count d := by
  simp [Index,Fintype.card_sigma,count]

theorem used_card (e : E) (d : E → ℕ) : Fintype.card (Used d e) = count d-d e := by
  have eq : Fintype.card {j : Index d // j.1 = e} = d e := by
    rw [← Fintype.card_fin (d e)]
    apply Fintype.card_congr
    symm
    refine Equiv.ofBijective (fun i => ⟨⟨e,i⟩,rfl⟩) ⟨?_,?_⟩
    · intro i j h
      exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
    rintro ⟨⟨a,i⟩,h⟩
    change a = e at h
    subst a
    exact ⟨i,rfl⟩
  unfold Used
  rw [Fintype.card_subtype_compl (p := fun j : Index d => j.1 = e),index_card,eq]

theorem placements (m : ℕ) (d : E → ℕ) :
    Fintype.card (Placement m d) = (m.descFactorial (count d))^4 := by
  simp only [Placement,Fintype.card_fun,Fintype.card_embedding_eq,index_card,V,Fintype.card_fin]

def completions (a : Placement m d) : Finset (Wiring E m) :=
  constraints (ι := Used d) (fun e j => a (base.src e) j.val) (fun e j => a (base.dst e) j.val)

theorem completion_count (hd : count d ≤ m) (a : Placement m d) :
    (completions a).card = ∏ e, (m-count d+d e).factorial := by
  unfold completions
  refine (constraint_count _ _ (fun e => (a (base.src e)).injective.comp Subtype.val_injective)
    (fun e => (a (base.dst e)).injective.comp Subtype.val_injective)).trans ?_
  apply prod_congr rfl
  intro i _
  have h : d i ≤ count d := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [used_card,show m-(count d-d i) = m-count d+d i by omega]

theorem realizes (a : Placement m d) (w : Wiring E m) :
    w ∈ completions a ↔ ∀ j : Index d, (j.1,fun v => a v j) ∈ marksIn w := by
  simp only [completions,constraints,Fintype.mem_piFinset,mem_filter,mem_univ,true_and,
    marksIn,Fits,shape,mem_erase,and_true]
  exact ⟨fun h j e he => h e ⟨j,he.symm⟩, fun h e j => h j.val e j.property.symm⟩

end IsingGraphCovers.Tetrahedron.Diamond
