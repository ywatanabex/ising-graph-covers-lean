module
public import IsingGraphCovers.Paper04.Matchings

/-! The exact multiplicity of ordered prescriptions in a section-free wiring. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

variable {m : ℕ} {d : E → ℕ} {w : Wiring E m}

abbrev OrderingFor (w : Wiring E m) (d : E → ℕ) :=
  (e : E) → (Fin (d e) ≃ ↥(chooseColour w e))

def arranged (p : OrderingFor w d) (j : Index d) : Mark m := (p j.1 j.2).val

theorem arranged_mem (p : OrderingFor w d) (j : Index d) :
    arranged p j ∈ marksIn w ∧ (arranged p j).1 = j.1 :=
  mem_filter.mp (p j.1 j.2).property

def layout (no : ¬base.HasSheet w) (p : OrderingFor w d) : Placement m d := fun v =>
  ⟨fun j => (arranged p j).2 v, by
    rintro ⟨a,i⟩ ⟨b,k⟩ h
    have eq := unique no (arranged_mem p ⟨a,i⟩).1 (arranged_mem p ⟨b,k⟩).1
      ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    have ab : a = b := (arranged_mem p ⟨a,i⟩).2.symm.trans
      ((congrArg Prod.fst eq).trans (arranged_mem p ⟨b,k⟩).2)
    subst b
    rw [show i = k from (p a).injective (Subtype.ext eq)]⟩

theorem layout_ok (no : ¬base.HasSheet w) (p : OrderingFor w d) :
    w ∈ completions (layout no p) := by
  rw [realizes]
  intro j
  have h := (arranged_mem p j).1
  convert h using 1
  exact Prod.ext (arranged_mem p j).2.symm rfl

theorem layout_card (no : ¬base.HasSheet w) (hw : profile w = d) :
    (univ.filter fun a : Placement m d => w ∈ completions a).card = ∏ i, (d i).factorial := by
  have he (i) : Fintype.card ↥(chooseColour w i) = d i := by
    rw [Fintype.card_coe]
    exact congrFun hw i
  have size : Fintype.card (OrderingFor w d) = ∏ i, (d i).factorial := by
    unfold OrderingFor
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (he i)).symm,Fintype.card_fin]
  rw [← size,← card_univ]
  symm
  apply card_bij (fun p _ => layout no p)
  · exact fun p _ => (mem_filter_univ _).mpr (layout_ok no p)
  · intro p _ q _ h
    funext i
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact Prod.ext ((arranged_mem p ⟨i,j⟩).2.trans (arranged_mem q ⟨i,j⟩).2.symm)
      (funext fun v => DFunLike.congr_fun (congrFun h v) ⟨i,j⟩)
  intro a ha
  have h := (realizes a w).mp (mem_filter.mp ha).2
  let f (i : E) (j : Fin (d i)) : ↥(chooseColour w i) :=
    ⟨(i,fun v => a v ⟨i,j⟩),mem_filter.mpr ⟨h ⟨i,j⟩,rfl⟩⟩
  have bij (i) : Function.Bijective (f i) := by
    rw [Fintype.bijective_iff_injective_and_card,he,Fintype.card_fin]
    refine ⟨?_,rfl⟩
    intro j k e
    have u : a 0 ⟨i,j⟩ = a 0 ⟨i,k⟩ := congrArg (fun x => x.val.2 0) e
    exact eq_of_heq (Sigma.mk.inj ((a 0).injective u)).2
  refine ⟨fun i => Equiv.ofBijective (f i) (bij i),mem_univ _,?_⟩
  funext v
  apply Function.Embedding.ext
  rintro ⟨i,j⟩
  rfl

theorem count_twice (hm : 1 < m) (d : E → ℕ) (f : Wiring E m → ℝ) :
    (∑ w ∈ population m d, f w) * (∏ i, ((d i).factorial:ℝ)) =
      ∑ a : Placement m d, ∑ w ∈ (population m d) ∩ completions a, f w := by
  simp only [← filter_mem_eq_inter,sum_filter]
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro w hw
  obtain ⟨hc,hd⟩ := (mem_filter.mp hw).2
  rw [← sum_filter,sum_const,nsmul_eq_mul,layout_card (connected_no_section conn rank_ge hm hc) hd,
    Nat.cast_prod,mul_comm]

end IsingGraphCovers.Tetrahedron.Diamond
