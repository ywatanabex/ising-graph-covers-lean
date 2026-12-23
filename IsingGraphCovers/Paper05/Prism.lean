module

public import IsingGraphCovers.Paper05.Allocation

/-! Example 6.9. Concrete edge IDs and the four-type reduction, with the
incoming-edge convention of Section 6. The two cliques are `true` and `false`.
`(c,i,j)` goes from `(c,i)` to `(c,j)` if `i ≠ j`, and across the matching
to `(!c,i)` otherwise. -/
@[expose] public section
noncomputable section
open Finset
namespace IsingGraphCovers.PaperV.Switch.Prism

abbrev Site := Fin 6
abbrev PairID := {ij : Site × Site // ij.1 < ij.2}
abbrev Edge := (Bool × PairID) ⊕ Site
abbrev Dart := Bool × Site × Site

theorem counts : Fintype.card PairID = 15 ∧ Fintype.card Edge = 36 ∧
    Fintype.card Dart = 72 := by
  have hp : Fintype.card PairID = 15 := by decide
  simp [Edge,Dart,hp,Site]

def edge : Dart → Edge
  | (c,i,j) => if h : i = j then .inr i
    else .inl (c,⟨(min i j,max i j),min_lt_max.mpr h⟩)

def reverse : Dart → Dart
  | (c,i,j) => if i = j then (!c,i,i) else (c,j,i)

theorem edge_reverse (d : Dart) : edge (reverse d) = edge d := by
  obtain ⟨c,i,j⟩ := d
  by_cases h : i = j
  · subst j; simp [edge,reverse]
  · simp [reverse,h,edge,Ne.symm h,min_comm j i,max_comm j i]

def internal (c : Bool) (i j : Site) : Finset Dart :=
  ((univ.erase i).erase j).image (fun k => (c,k,i))

def incoming : Dart → Finset Dart
  | (c,i,j) => if i = j then internal c i j else insert (!c,i,i) (internal c i j)

theorem five_incoming (d : Dart) : (incoming d).card = 5 := by
  obtain ⟨c,i,j⟩ := d
  have hcard : (univ.erase i).card = 5 := by simp [Site]
  have hinj : Function.Injective (fun k : Site => (c,k,i)) := fun _ _ h => congrArg Prod.fst (congrArg Prod.snd h)
  by_cases h : i = j
  · subst j; simp [incoming,internal,card_image_of_injective _ hinj,hcard]
  · have hm : (!c,i,i) ∉ internal c i j := by simp [internal]
    rw [incoming, ite_eq_right h,card_insert_of_notMem hm,internal,card_image_of_injective _ hinj,
      card_erase_of_mem (show j ∈ univ.erase i by simp [Ne.symm h]),hcard]

def proportion (z : ℝ) : Edge → ℝ
  | .inl (c,_) => (1 + if c then z else -z) / 36
  | .inr _ => 1/36

theorem simplex {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (∀ e, 0 < proportion z e) ∧ ∑ e, proportion z e = 1 := by
  obtain ⟨hl,hr,_⟩ := allocation hz
  constructor
  · rintro (⟨c,k⟩|i)
    · cases c <;> simp [proportion,hl,← sub_eq_add_neg,hr]
    · norm_num [proportion]
  · rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
    simp [proportion,counts.1]
    ring

def classes (a b m : ℝ) : Edge → ℝ
  | .inl (c,_) => if c then a else b
  | .inr _ => m

def vector (v p q : ℝ) : Dart → ℝ
  | (c,i,j) => if i = j then (if c then p else q) else (if c then 1 else v)

private theorem internal_sum (a b m v p q : ℝ) (c : Bool) (i j : Site) :
    ∑ d ∈ internal c i j, classes a b m (edge d) * vector v p q d =
      (if i = j then 5 else 4) * ((if c then a else b) * (if c then 1 else v)) := by
  have hinj : Function.Injective (fun k : Site => (c,k,i)) := fun _ _ h => congrArg Prod.fst (congrArg Prod.snd h)
  rw [internal,sum_image hinj.injOn]
  have hc : ((univ.erase i).erase j).card = if i = j then 5 else 4 := by
    by_cases h : i = j
    · subst j; simp [Site]
    · rw [ite_eq_right h,card_erase_of_mem (show j ∈ univ.erase i by simp [Ne.symm h])]
      simp [Site]
  trans ∑ _k ∈ (univ.erase i).erase j, (if c then a else b) * (if c then 1 else v)
  · apply sum_congr rfl
    intro k hk
    have hki := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [edge,vector,classes,hki]
  · simp [sum_const,hc,nsmul_eq_mul]

/-- The scalar equation yields an actual positive vector on all 72 darts. -/
theorem lift_four_types {a b m t : ℝ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (ht : 0 < t) (hp : 0 < 1-4*a*t)
    (he : (1-4*a*t)*(1-4*b*t) - 25*a*b*m^2*t^4 = 0) :
    ∃ y : Dart → ℝ, (∀ d, 0 < y d) ∧
      ∀ d, y d = t * ∑ e ∈ incoming d, classes a b m (edge e) * y e := by
  obtain ⟨v,p,q,hv,hp',hq,h₁,h₂,h₃,h₄⟩ := (four_types ha hb hm ht hp).mpr he
  refine ⟨vector v p q,?_,?_⟩
  · rintro ⟨c,i,j⟩
    rw [vector]
    split_ifs <;> positivity
  · rintro ⟨c,i,j⟩
    by_cases h : i = j
    · subst j
      rw [incoming,ite_eq_left rfl,internal_sum]
      cases c <;> simp only [vector,ite_true,Bool.false_eq_true,ite_false] <;> first
        | linear_combination h₄
        | linear_combination h₃
    · have hn : (!c,i,i) ∉ internal c i j := by simp [internal]
      rw [incoming,ite_eq_right h,sum_insert hn,internal_sum]
      cases c <;> simp [vector,edge,classes,h] <;> first
        | linear_combination h₂
        | linear_combination h₁

theorem edge_weight (N r z : ℝ) (e : Edge) :
    1 - 48 * (r * proportion z e) / N =
    classes (A (4*r/(3*N)) z) (A (4*r/(3*N)) (-z)) (1-4*r/(3*N)) e := by
  rcases e with ⟨c,k⟩ | i
  · cases c <;> simp [classes,proportion,A] <;> ring
  · simp [classes,proportion]; ring

theorem prism_vector {N r z t : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hs : 4*r/(3*N) ∈ Set.Ioo (0:ℝ) (1/4)) (ht : 0 < t)
    (hp : 0 < 1-4*A (4*r/(3*N)) z*t) (he : P (4*r/(3*N)) z (5*t) = 0) :
    ∃ y : Dart → ℝ, (∀ d, 0 < y d) ∧
      ∀ d, y d = t * ∑ e ∈ incoming d, (1 - 48*(r*proportion z (edge e))/N) * y e := by
  rw [normalization] at he
  simp only [edge_weight]
  apply lift_four_types _ _ _ ht hp ((mul_eq_zero.mp he).resolve_left (by norm_num))
  · unfold A; nlinarith [hz.2,hs.1,hs.2]
  · unfold A; nlinarith [hz.1,hs.1,hs.2]
  · linarith [hs.2]

end IsingGraphCovers.PaperV.Switch.Prism
