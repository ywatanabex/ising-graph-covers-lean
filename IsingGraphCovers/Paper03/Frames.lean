module
public import IsingGraphCovers.Paper03.Pair

/-! Labelled blocks, without any freeness assumption on the input tuple.
An ordered position within a block is retained, a numbering of blocks is not. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Frames
open Finset Equiv
open scoped Classical
abbrev Cells (d m : ℕ) := Fin d × Fin m
variable {d m : ℕ} [NeZero d]
def layout (p : Perm (Cells d m)) :=
  univ.image (fun x : Fin m => fun j : Fin d => p (j,x))

def layouts (d m : ℕ) := univ.image (layout (d := d) (m := m))

def renumber (p : Perm (Cells d m)) (σ : Perm (Fin m)) : Perm (Cells d m) :=
  ((Equiv.refl _).prodCongr σ).trans p

theorem same (p q : Perm (Cells d m)) :
    layout q = layout p ↔ ∃ σ, renumber p σ = q := by
  constructor
  · intro e
    have h (x : Fin m) : ∃ y : Fin m, ∀ j : Fin d, p (j,y) = q (j,x) := by
      have mem : (fun j => q (j,x)) ∈ layout p := by
        rw [← e]
        exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨y,_,hy⟩ := mem_image.mp mem
      exact ⟨y,congrFun hy⟩
    choose f hf using h
    have inj : Function.Injective f := by
      intro x y he
      have a := hf x 0
      rw [he,hf] at a
      exact (congrArg Prod.snd (q.injective a)).symm
    refine ⟨Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩,?_⟩
    apply Perm.ext
    rintro ⟨j,x⟩
    exact hf x j
  rintro ⟨σ,rfl⟩
  ext a
  simp only [layout,mem_image,mem_univ,true_and,renumber,Equiv.trans_apply,
    prodCongr_apply,Prod.map_apply,refl_apply]
  exact (σ.surjective.exists (p := fun x => (fun j => p (j,x)) = a)).symm

theorem count (d m : ℕ) [NeZero d] : (layouts d m).card * m.factorial = (d*m).factorial := by
  have fibre (L) (hL : L ∈ layouts d m) :
      #{p : Perm (Cells d m) | layout p = L} = m.factorial := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp hL
    have h : univ.filter (fun q : Perm (Cells d m) => layout q = layout p) =
        univ.image (renumber p) := by
      ext q
      simp [same]
    rw [h,card_image_of_injective,card_univ,Fintype.card_perm,Fintype.card_fin]
    intro σ τ he
    apply Perm.ext
    intro x
    exact congrArg Prod.snd (p.injective (show p (0,σ x) = p (0,τ x) from
      DFunLike.congr_fun he (0,x)))
  have h := card_eq_sum_card_fiberwise (s := univ) (t := layouts d m)
    (f := layout) (fun x hx => mem_image_of_mem _ hx)
  rw [sum_congr rfl fibre,sum_const,smul_eq_mul,card_univ,Fintype.card_perm,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h.symm

omit [NeZero d] in
theorem remainders (d m l : ℕ) [NeZero d] :
    (d*m+l).choose l * (layouts d m).card * m.factorial * l.factorial = (d*m+l).factorial := by
  rw [mul_assoc _ (layouts d m).card,count,Nat.add_choose_mul_factorial_mul_factorial]

variable {U Y : Type}
def output (enc : Perm (Cells d m) → U → Y) (S : Finset U) :=
  (univ ×ˢ S).image fun a => enc a.1 a.2

/-- A prescribed numbering for each layout counts exact encodings.
Recognition and injectivity make this a lower bound on all labelled outputs. -/
theorem lower (enc : Perm (Cells d m) → U → Y) (S : Finset U)
    (read : Y → Finset (Fin d → Cells d m))
    (recover : ∀ p x, read (enc p x) = layout p)
    (inj : ∀ p, Function.Injective (enc p)) :
    (d*m).factorial * S.card ≤ (output enc S).card * m.factorial := by
  have ex (L : layouts d m) : ∃ p, layout p = L.val := by
    obtain ⟨p,_,h⟩ := mem_image.mp L.property
    exact ⟨p,h⟩
  choose f hf using ex
  let g (a : (layouts d m) × S) : ↥(output enc S) :=
    ⟨enc (f a.1) a.2,mem_image.mpr ⟨(f a.1,a.2.val),mem_product.mpr ⟨mem_univ _,a.2.2⟩,rfl⟩⟩
  have ig : Function.Injective g := by
    rintro ⟨L,x⟩ ⟨M,y⟩ h
    have e : enc (f L) x.val = enc (f M) y.val := congrArg Subtype.val h
    have t := congrArg read e
    rw [recover,recover,hf,hf] at t
    obtain rfl : L = M := Subtype.ext t
    exact Prod.ext rfl (Subtype.ext (inj _ e))
  have h := Fintype.card_le_of_injective _ ig
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  rw [← count d m,mul_right_comm]
  exact Nat.mul_le_mul_right _ h

theorem exact_output (enc : Perm (Cells d m) → U → Y) (S : Finset U)
    (read : Y → Finset (Fin d → Cells d m))
    (recover : ∀ p x, read (enc p x) = layout p)
    (inj : ∀ p, Function.Injective (enc p))
    (closed : ∀ p σ x, x ∈ S → ∃ y ∈ S, enc (renumber p σ) x = enc p y) :
    (output enc S).card * m.factorial = (d*m).factorial * S.card := by
  apply le_antisymm _ (lower enc S read recover inj)
  have ex (L : layouts d m) : ∃ p, layout p = L.val := by
    obtain ⟨p,_,h⟩ := mem_image.mp L.property
    exact ⟨p,h⟩
  choose f hf using ex
  let g (a : (layouts d m) × S) : ↥(output enc S) :=
    ⟨enc (f a.1) a.2,mem_image.mpr ⟨(f a.1,a.2.val),mem_product.mpr ⟨mem_univ _,a.2.2⟩,rfl⟩⟩
  have sg : Function.Surjective g := by
    rintro ⟨z,hz⟩
    obtain ⟨⟨q,x⟩,hx,rfl⟩ := mem_image.mp hz
    let L : layouts d m := ⟨layout q,mem_image_of_mem _ (mem_univ _)⟩
    obtain ⟨σ,hσ⟩ := (same (f L) q).mp (hf L).symm
    obtain ⟨y,hy,e⟩ := closed (f L) σ x (mem_product.mp hx).2
    rw [hσ] at e
    exact ⟨(L,⟨y,hy⟩),Subtype.ext e.symm⟩
  have h := Fintype.card_le_of_surjective _ sg
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at h
  rw [← count d m,mul_right_comm (layouts d m).card]
  exact Nat.mul_le_mul_right _ h

/-- Recover the layout from the recognizable starts and the successor. -/
def scan (a : Perm (Cells d m)) (test : Cells d m → Prop) :=
  (univ.filter test).image fun x => fun i : Fin d => (a ^ i.val) x

def turn (d m : ℕ) : Perm (Cells d m) := (finRotate d).prodCongr (Equiv.refl _)

theorem scan_eq (p : Perm (Cells d m)) (test : Cells d m → Prop)
    (h : ∀ x, test (p x) ↔ x.1 = 0) :
    scan (p * turn d m * p⁻¹) test = layout p := by
  have move (x : Fin m) (i : Fin d) : ((p * turn d m * p⁻¹) ^ i.val) (p (0,x)) = p (i,x) := by
    have a (k : ℕ) : ((p * turn d m * p⁻¹) ^ k) (p (0,x)) =
        p ((finRotate d)^[k] 0,x) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ',Perm.mul_apply,ih,Function.iterate_succ_apply']
        simp [turn]
    rw [a,← finCycle_eq_finRotate_iterate]
    simp
  ext u
  constructor
  · intro hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨i,x⟩,rfl⟩ := p.surjective z
    obtain rfl : i = 0 := (h _).mp (mem_filter.mp hz).2
    exact mem_image.mpr ⟨x,mem_univ _,funext fun i => (move x i).symm⟩
  intro hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨p (0,x),mem_filter.mpr ⟨mem_univ _,(h _).mpr rfl⟩,funext (move x)⟩

end IsingGraphCovers.Frames
