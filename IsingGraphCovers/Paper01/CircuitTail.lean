module
public import IsingGraphCovers.Paper01.EvenGas

/-! Deterministic pressure error in zero field, uniform over labelled lifts. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open Finset Hidden
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {m : ℕ} {w : Wiring E m} {t : ℝ}

theorem geom {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 1/2) (k n : ℕ) :
    ∑ i ∈ Finset.Ico k n, u^i ≤ 2 * u^k := by
  have bd : ∀ N : ℕ, ∑ i ∈ range N, u^i ≤ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ]
      rw [← sum_mul,pow_zero]
      linarith [mul_le_mul_of_nonneg_right ih hu]
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (bd _) (by positivity)

private theorem per_edge (B : Finset (Inputs E m)) (a : E × Fin m)
    (k : ℕ) (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2)
    (hb : ∀ C ∈ B, IsCircuit (G.lift w) C ∧ k ≤ C.card) :
    ∑ C ∈ B with a ∈ C, t^C.card ≤ 2 * (alphabet E*t)^k := by
  let n := Fintype.card (E × Fin m) + 1
  have h (C) (hc : C ∈ B.filter (a ∈ ·)) : C.card ∈ Finset.Ico k n :=
    Finset.mem_Ico.mpr ⟨(hb _ (mem_filter.mp hc).1).2,Nat.lt_succ_of_le C.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to h]
  have h0 := alphabet_ge E
  refine le_trans ?_ (geom (mul_nonneg (by linarith) ht) ht' k n)
  refine sum_le_sum fun r _ => ?_
  rw [sum_congr rfl (g := fun _ => t^r) (fun C hC => by rw [(mem_filter.mp hC).2]),
    sum_const,nsmul_eq_mul,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
  apply through (G := G) (w := w)
  intro C hC
  obtain ⟨hc,eq⟩ := mem_filter.mp hC
  obtain ⟨hc,ha⟩ := mem_filter.mp hc
  exact ⟨(hb C hc).1,ha,eq.le⟩

theorem tail (B : Finset (Inputs E m)) (k : ℕ) (ht : 0 ≤ t)
    (ht' : alphabet E*t ≤ 1/2) (hb : ∀ C ∈ B, IsCircuit (G.lift w) C ∧ k ≤ C.card)
    {A : Inputs E m} (hit : Hits A B) :
    ∑ C ∈ B, t^C.card ≤ A.card * (2 * (alphabet E*t)^k) := by
  calc
    _ ≤ ∑ C ∈ B, ∑ a ∈ A, if a ∈ C then t^C.card else 0 := by
      refine sum_le_sum fun C hC => ?_
      obtain ⟨a,ha,hA⟩ := hit C hC
      exact le_trans (by simp [ha]) (Finset.single_le_sum (f := fun b => if b ∈ C then t^C.card else 0)
        (fun _ _ => by split <;> positivity) hA)
    _ ≤ ∑ _ ∈ A, 2 * (alphabet E*t)^k := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← sum_filter]
      exact per_edge B a k ht ht' hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem gas_tail {g R : ℕ} (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2)
    (hg : ∀ C ∈ circuits (G.lift w), g ≤ C.card) :
    gas (G.lift w) t ≤ exp (
      (shortest (G.lift w) g).card * t^g +
      capacity G w R * (2 * (alphabet E*t)^(g+1)) +
      Fintype.card E * (m:ℝ) * (2 * (alphabet E*t)^(R+1))) := by
  let ALL := circuits (G.lift w)
  let B := ALL.filter fun C => C.card ≠ g
  let M := B.filter fun C => C.card ≤ R
  let L := B.filter fun C => ¬ C.card ≤ R
  have hm (C) (hc : C ∈ M) : IsCircuit (G.lift w) C ∧ g+1 ≤ C.card := by
    obtain ⟨h,hne⟩ := mem_filter.mp (mem_filter.mp hc).1
    exact ⟨(mem_filter.mp h).2, lt_of_le_of_ne (hg C h) (Ne.symm hne)⟩
  obtain ⟨A,hit,bd⟩ := cut_bound (G := G) (w := w) (R := R) M
    (fun C hc => detours (hm C hc).1 (mem_filter.mp hc).2)
  have hl (C) (hc : C ∈ L) : IsCircuit (G.lift w) C ∧ R+1 ≤ C.card := by
    obtain ⟨h,hn⟩ := mem_filter.mp hc
    exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,lt_of_not_ge hn⟩
  have hL : Hits univ L := by
    intro C hC
    obtain ⟨a,ha⟩ := (hl C hC).1.1
    exact ⟨_,ha,mem_univ a⟩
  refine (upper _ ht).trans (exp_le_exp.mpr ?_)
  rw [← sum_filter_add_sum_filter_not ALL (fun C => C.card = g),
    ← sum_filter_add_sum_filter_not B (fun C => C.card ≤ R)]
  have hs : ∑ C ∈ shortest (G.lift w) g, t^C.card = (shortest (G.lift w) g).card * t^g := by
    rw [sum_congr rfl (g := fun _ => t^g) (fun C hc => by rw [(mem_filter.mp hc).2]),
      sum_const,nsmul_eq_mul]
  unfold shortest at hs
  unfold ALL
  rw [hs,← add_assoc]
  refine add_le_add (add_le_add le_rfl ((tail M _ ht ht' hm hit).trans ?_)) ?_
  · have : 0 ≤ alphabet E := by linarith [alphabet_ge E]
    gcongr
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
    tail L _ ht ht' hl hL

end IsingGraphCovers.Circuit
