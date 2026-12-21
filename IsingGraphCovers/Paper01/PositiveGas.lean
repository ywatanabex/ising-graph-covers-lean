module
public import IsingGraphCovers.Paper01.AnimalCount

/-! A finite positive polymer gas. Only singleton admissibility and the
empty configuration are used for the lower bound. The upper bound forgets exclusions. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Polymer
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Circuit Hidden

variable {α : Type} [DecidableEq α]

structure Gas (α : Type) [DecidableEq α] where
  atoms : Finset (Finset α)
  w : Finset α → ℝ
  nn : ∀ C ∈ atoms, 0 ≤ w C
  allowed : Finset (Finset (Finset α))
  sub : ∀ U ∈ allowed, U ⊆ atoms
  vacuum : ∅ ∈ allowed
  single : ∀ C ∈ atoms, {C} ∈ allowed

def Gas.sum (P : Gas α) := ∑ U ∈ P.allowed, ∏ C ∈ U, P.w C

theorem Gas.lower (P : Gas α) {A : Finset (Finset α)} (h : A ⊆ P.atoms) {x : ℝ}
    (hw : ∀ C ∈ A, x ≤ P.w C) : 1 + A.card*x ≤ P.sum := by
  let S := A.image (fun C => ({C} : Finset (Finset α)))
  have hS : insert ∅ S ⊆ P.allowed := by
    refine Finset.insert_subset P.vacuum ?_
    intro U hU
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hU
    exact P.single _ (h hC)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun U => ∏ C ∈ U, P.w C)
    hS fun U hu _ => prod_nonneg fun C hc => P.nn C (P.sub _ hu hc))
  have e : (∅ : Finset (Finset α)) ∉ S := by simp [S]
  rw [sum_insert e,Finset.prod_empty]
  apply add_le_add le_rfl
  unfold S
  rw [sum_image (by intro x _ y _ h; simpa using h)]
  simpa using sum_le_sum hw

theorem Gas.one (P : Gas α) : 1 ≤ P.sum := by
  simpa using P.lower (A := ∅) (x := 0) (by simp) (by simp)

theorem Gas.upper (P : Gas α) : P.sum ≤ exp (∑ C ∈ P.atoms, P.w C) := by
  calc
    _ ≤ ∑ U ∈ P.atoms.powerset, ∏ C ∈ U, P.w C :=
      sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (P.sub _ h))
        (fun _ h _ => prod_nonneg fun C hc => P.nn _ (mem_powerset.mp h hc))
    _ = ∏ C ∈ P.atoms, (1 + P.w C) := (prod_one_add _).symm
    _ ≤ _ := by
      rw [Real.exp_sum]
      apply Finset.prod_le_prod₀
      · exact fun C h => add_nonneg zero_le_one (P.nn C h)
      exact fun C _ => by rw [add_comm]; exact add_one_le_exp _

variable [Fintype α] {R : α → Finset α} {D : ℕ}

/-- Summable mass of all polymers of size at least k meeting a prescribed set. -/
theorem mass (A : Finset (Finset α)) (F : Finset α)
    (deg : ∀ a, (R a).card ≤ D) (self : ∀ a, a ∈ R a)
    {W : Finset α → ℝ} {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (low : (2:ℝ)^D*x ≤ 1/2)
    (h : ∀ C ∈ A, Joined R C ∧ k ≤ C.card ∧ 0 ≤ W C ∧ W C ≤ x^C.card)
    (hit : ∀ C ∈ A, ∃ a ∈ C, a ∈ F) :
    ∑ C ∈ A, W C ≤ F.card * (2*((2:ℝ)^D*x)^k) := by
  calc
    _ ≤ ∑ C ∈ A, ∑ a ∈ F, if a ∈ C then W C else 0 := by
      refine sum_le_sum fun C hc => ?_
      obtain ⟨a,ha,hf⟩ := hit C hc
      have nn := (h C hc).2.2.1
      exact le_trans (by simp [ha]) (Finset.single_le_sum (f := fun b => if b ∈ C then W C else 0)
        (fun _ _ => by split <;> positivity) hf)
    _ ≤ ∑ _ ∈ F, 2*((2:ℝ)^D*x)^k := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      let n := Fintype.card α + 1
      have onto (C) (hc : C ∈ A.filter (a ∈ ·)) : C.card ∈ Finset.Ico k n :=
        Finset.mem_Ico.mpr ⟨(h _ (mem_filter.mp hc).1).2.1,Nat.lt_succ_of_le C.card_le_univ⟩
      rw [← Finset.sum_fiberwise_of_maps_to onto]
      apply le_trans _ (Circuit.geom (by positivity) low k n)
      refine sum_le_sum fun r _ => ?_
      let B := (A.filter (a ∈ ·)).filter (fun C => C.card = r)
      have bd : B.card ≤ (2^D)^r := count R deg a (self a) B (by
        intro C hc
        obtain ⟨c,e⟩ := mem_filter.mp hc
        obtain ⟨b,hb⟩ := mem_filter.mp c
        exact ⟨(h _ b).1,e,hb⟩)
      apply le_trans (b := ∑ _ ∈ B, x^r)
      · refine sum_le_sum fun C hc => ?_
        obtain ⟨c,e⟩ := mem_filter.mp hc
        exact (h C (mem_filter.mp c).1).2.2.2.trans_eq (by rw [e])
      rw [sum_const,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bd) (pow_nonneg hx _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end IsingGraphCovers.Polymer
