module
public import IsingGraphCovers.Paper04.Avoidance
public import IsingGraphCovers.Paper04.FixedTrial

/-! Four ordered families of triangles in the three free permutations of the star gauge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.FourFaces
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

abbrev Plan (m k : ℕ) := (E × Fin k) ↪ Fin m
variable {m k : ℕ} (a : Plan m k)

def Pairing (r s t : E) (f p : Perm m) : Prop :=
  (∀ j, p (a (r,j)) = a (r,j)) ∧ (∀ j, p (a (s,j)) = a (t,j)) ∧
  ∀ i, (¬∃ j, i = a (r,j)) → (¬∃ j, i = a (s,j)) → p i ≠ i ∧ p i ≠ f i

def choices (r s t : E) (f : Perm m) := univ.filter (Pairing a r s t f)

theorem choices_count (hm : 2*k+5 ≤ m) (r s t : E) (rs : r ≠ s) (rt : r ≠ t) (f : Perm m) :
    (m-2*k-4).factorial ≤ (choices a r s t f).card := by
  let u := fun (e : E) (x : Bool × Fin k) => a (if x.1 then (r,x.2) else (e,x.2))
  have inj (e) (he : r ≠ e) : Function.Injective (u e) := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have h' := a.injective h
    cases b <;> cases c <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,
      Prod.mk.injEq,Ne.symm he,true_and,false_and]
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair _ _ (inj s rs) (inj t rt)
  let S := (univ.image (u s))ᶜ
  have hs : S.card = m-2*k := by
    rw [card_compl,card_image_of_injective _ (inj s rs),card_univ]
    simp
  have l := options_count 1 f p S (by omega)
  rw [hs] at l
  apply l.trans
  apply card_le_card
  intro q hq
  obtain ⟨eq,h⟩ := (mem_filter.mp hq).2
  have spec (x) : q (u s x) = u t x := by
    rw [eq _ (by simp [S]),hp]
  refine (mem_filter_univ _).mpr ⟨fun j => spec (true,j),fun j => spec (false,j),?_⟩
  intro i hr hu
  apply h
  apply mem_compl.mpr
  intro hi
  obtain ⟨⟨b,j⟩,_,rfl⟩ := mem_image.mp hi
  cases b
  · exact hu ⟨j,rfl⟩
  exact hr ⟨j,rfl⟩

def event (w : Wiring Three m) : Prop :=
  Pairing a 0 3 4 1 (w third) ∧
  Pairing a 2 4 5 (w third).symm (w fifth) ∧
  Pairing a 1 3 5 ((w third).trans (w fifth)) (w fourth)

def trials := univ.filter (event a)

def assemble (u : Σ _ : Perm m, Σ _ : Perm m, Perm m) : Wiring Three m :=
  fun e => if e = third then u.1 else if e = fourth then u.2.2 else u.2.1

theorem trials_count (hm : 2*k+5 ≤ m) :
    (m-2*k-4).factorial ^ 3 ≤ (trials a).card := by
  let X := choices a 0 3 4 1
  let Y := fun p : Perm m => choices a 2 4 5 p.symm
  let Z := fun (p q : Perm m) => choices a 1 3 5 (p.trans q)
  let S := X.sigma fun p => (Y p).sigma (Z p)
  have sub : S.card ≤ (trials a).card := by
    apply card_le_card_of_injOn assemble
    · rintro ⟨p,q,r⟩ h
      obtain ⟨x,y⟩ := mem_sigma.mp h
      obtain ⟨v,z⟩ := mem_sigma.mp y
      apply (mem_filter_univ _).mpr
      simp only [event,assemble,ite_true,show fourth ≠ third by decide,show fifth ≠ third by decide,
        show fifth ≠ fourth by decide,ite_false]
      exact ⟨(mem_filter.mp x).2,(mem_filter.mp v).2,(mem_filter.mp z).2⟩
    rintro ⟨p,q,r⟩ _ ⟨u,v,z⟩ _ h
    have x := congrFun h third
    have y := congrFun h fifth
    have t := congrFun h fourth
    simp only [assemble,ite_true,show fourth ≠ third by decide,show fifth ≠ third by decide,
      show fifth ≠ fourth by decide,ite_false] at x y t
    rw [x,y,t]
  let L := (m-2*k-4).factorial
  apply le_trans _ sub
  unfold S
  rw [card_sigma]
  calc
    L^3 = L * (L*L) := by ring
    _ ≤ X.card*(L*L) := Nat.mul_le_mul_right _ (choices_count a hm _ _ _ (by decide) (by decide) _)
    _ = ∑ _ ∈ X, L*L := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro p _
      rw [card_sigma]
      calc
        _ ≤ (Y p).card * L := Nat.mul_le_mul_right _
          (choices_count a hm _ _ _ (by decide) (by decide) _)
        _ = ∑ _ ∈ Y p, L := by rw [sum_const,smul_eq_mul]
        _ ≤ _ := sum_le_sum fun q _ => choices_count a hm _ _ _ (by decide) (by decide) _

end IsingGraphCovers.Tetrahedron.FourFaces
