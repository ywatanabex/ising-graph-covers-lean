module
public import IsingGraphCovers.Paper04.SeedCount

/-! An explicit lower bound for every connected profile with at least two unused sheets. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

def factor (h k : ℕ) : ℝ :=
  ((h+k).factorial:ℝ) / k.factorial * ((h:ℝ)/(h+k))

def seedBound (m h : ℕ) (d : E → ℕ) :=
  (m.factorial:ℝ)^4 / (h.factorial:ℝ)^4 * ∏ e, factor h (d e)

private theorem step (h k : ℕ) (hh : 0 < h) :
    factor h (k+1) * (k+1:ℝ) = factor h k * (h+k:ℝ) := by
  unfold factor
  rw [← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem seed_step (m h : ℕ) (hh : 0 < h) (d : E → ℕ) (e : E) :
    seedBound (m+1) h (bump d e) * (d e+1:ℝ) =
      seedBound m h d * ((h+d e:ℝ)*(m+1:ℝ)^4) := by
  have rest : (∏ i ∈ univ.erase e, factor h (bump d e i)) =
      ∏ i ∈ univ.erase e, factor h (d i) := by
    apply prod_congr rfl
    intro i hi
    simp [bump,(mem_erase.mp hi).1]
  unfold seedBound
  rw [← mul_prod_erase _ _ (mem_univ e),← mul_prod_erase _ (fun i => factor h (d i)) (mem_univ e),
    rest,show bump d e e = d e+1 by simp [bump],Nat.factorial_succ]
  push_cast
  rw [mul_assoc,mul_right_comm (factor h (d e+1)),step _ _ hh]
  ring

theorem previous (d : E → ℕ) : d = 0 ∨ ∃ b e, d = bump b e := by
  by_cases hd : ∀ i, d i = 0
  · exact .inl (funext hd)
  push Not at hd
  obtain ⟨e,he⟩ := hd
  refine .inr ⟨Function.update d e (d e-1),e,?_⟩
  funext i
  by_cases h : i = e
  · subst i
    simp [bump,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]
  simp [bump,h]

theorem population_lower (m : ℕ) (d : E → ℕ) (hd : count d + 2 ≤ m) :
    seedBound m (m-count d) d ≤ ((m-count d:ℕ):ℝ)^3 * (population m d).card := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rcases previous d with rfl | ⟨b,e,rfl⟩
    · have hm : 1 < m+1 := by omega
      have h : (m+1:ℝ) ≠ 0 := by positivity
      have v : ((m+1).factorial:ℝ)^4 ≠ 0 := by positivity
      rw [show count 0 = 0 by simp [count],Nat.sub_zero]
      simpa [seedBound,factor,div_self h,div_self v,E] using seed_size hm
    rw [bump_count] at hd ⊢
    rw [Nat.add_sub_add_right]
    have hm : 1 < m := by omega
    have recu := ih b (by omega)
    have ins : (↑(population m b).card : ℝ) *
        (((m-count b:ℕ):ℝ)+b e) * (m+1:ℝ)^4 ≤
        (population (m+1) (bump b e)).card * (b e+1:ℝ) := by
      rw [mul_assoc]
      exact_mod_cast insert_bound hm b e
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < b e+1 by positivity)
    rw [seed_step _ _ (by omega),mul_assoc _ (↑(population _ _).card : ℝ)]
    refine (mul_le_mul_of_nonneg_right recu (by positivity)).trans ?_
    rw [mul_assoc,← mul_assoc (↑(population m b).card : ℝ)]
    exact mul_le_mul_of_nonneg_left ins (by positivity)

end IsingGraphCovers.Tetrahedron.Diamond
