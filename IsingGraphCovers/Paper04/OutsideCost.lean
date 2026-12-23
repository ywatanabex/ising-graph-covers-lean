module
public import IsingGraphCovers.Paper04.Frozen

/-! Decode short circuits outside a fixed subgraph. The reserved triangle
edges are decoded first, so longer detours may pass through them. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Circuit Restricted Finset Hidden Real
open scoped Classical
variable {m : ℕ} {w : Wiring E m} {t b X : ℝ} {A F P₀ : SetOf m}

theorem outside_cost (ht : 0 < t) (half : alphabet E*t ≤ 1/2)
    (small : 2*(alphabet E*t)^4 ≤ b)
    (inc : P₀ ⊆ A) (apart : Disjoint P₀ F) (cover : ∀ C ∈ shortest (base.lift w) 3, C ⊆ A)
    (res : Reserved w A F) (cost : part (base.lift w) A t ≤ exp (X + b * F.card))
    {R : ℕ} (hr : 1 ≤ R) :
    ∃ S, Disjoint P₀ S ∧ Short base w (R*3) S ∧
      gas (base.lift w) t ≤ exp (X + b*S.card +
        Fintype.card E * (m:ℝ) * (2*(alphabet E*t)^(R+1))) := by
  let H := base.lift w
  let M := (outside H A).filter fun C => C.card ≤ R
  let B := (outside H A).filter fun C => ¬ C.card ≤ R
  have Mprop (C) (hc : C ∈ M) : IsCircuit H C ∧ 4 ≤ C.card := by
    obtain ⟨h,no⟩ := mem_filter.mp (mem_filter.mp hc).1
    have c := (mem_filter.mp h).2
    exact ⟨c,lt_of_le_of_ne (girth.lift w c) (fun e => no (cover _ (mem_filter.mpr ⟨h,e.symm⟩)))⟩
  have hd : ∀ C ∈ M, Detours base w R C ∧ ¬ C ⊆ A := fun C hc =>
    ⟨detours (Mprop _ hc).1 (mem_filter.mp hc).2,(mem_filter.mp (mem_filter.mp hc).1).2⟩
  obtain ⟨D,sub,hit,decode⟩ := escape_cut M hd
  have dis : Disjoint F D :=
    disjoint_left.mpr fun a ha hb => Finset.mem_compl.mp (sub hb) (res.1 ha)
  have old (a) (ha : a ∈ F) := (res.2 a ha _ (Finset.Subset.refl _)).weaken
    (union_subset_union (Finset.Subset.refl F) sub)
  have short : Short base w (R*3) (F ∪ D) := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact (old _ ha).mono (Nat.le_mul_of_pos_left _ hr)
    have route := decode a ha
    apply route.substitute
    rintro ⟨e,i⟩ hi
    by_cases h : (e,i) ∈ F
    · exact old _ h
    exact (Route.fwd (show (e,i) ∉ F ∪ D by simp [hi,h]) Route.stay :
      Route base w (F ∪ D) 1 _ _).mono (show 1 ≤ 3 by decide)
  refine ⟨F ∪ D,disjoint_union_right.mpr ⟨apart,?_⟩,short,?_⟩
  · exact disjoint_left.mpr fun a ha h => (mem_compl.mp (sub h)) (inc ha)
  have bprop (C) (hc : C ∈ B) : IsCircuit H C ∧ R+1 ≤ C.card :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1).2,lt_of_not_ge (mem_filter.mp hc).2⟩
  have hits : Hits univ B := by
    intro C hC
    obtain ⟨a,ha⟩ := (bprop _ hC).1.1
    exact ⟨a,ha,mem_univ _⟩
  refine (Restricted.upper H A ht.le).trans
    ((mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans ?_)
  rw [card_union_of_disjoint dis,Nat.cast_add,mul_add,← add_assoc,← exp_add,
    ← sum_filter_add_sum_filter_not (outside H A) (fun C => C.card ≤ R),← add_assoc]
  apply exp_le_exp.mpr
  apply add_le_add
  · rw [mul_comm b (D.card:ℝ)]
    exact add_le_add le_rfl ((tail M _ ht.le half Mprop hit).trans
      (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _)))
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using tail B _ ht.le half bprop hits

def decay (J : ℝ) := -log (alphabet E * tanh J) / 3

theorem decay_pos {J : ℝ} (h : Small E 3 J) : 0 < decay J :=
  div_pos (neg_pos.mpr (log_neg (mul_pos (by linarith [alphabet_ge E]) h.pos)
    (h.half.trans_lt (by norm_num)))) (by norm_num)

theorem decode_bound {J : ℝ} (H : Law J) (h : Small E 3 J)
    (small : 2*(alphabet E*tanh J)^4 ≤ b)
    (inc : P₀ ⊆ A) (apart : Disjoint P₀ F) (cover : ∀ C ∈ shortest (base.lift w) 3, C ⊆ A)
    (res : Reserved w A F)
    (cost : part (base.lift w) A (tanh J) ≤ exp (X + b*F.card))
    {R : ℕ} (hr : 3 ≤ R) :
    ∃ S, Disjoint P₀ S ∧ Short base w R S ∧
      base.gain (couplings J) 0 (P J) w - X ≤ b*S.card +
        2*Fintype.card E*m*exp (-decay J * R) := by
  obtain ⟨S,ds,sh,bd⟩ := outside_cost h.pos h.half small inc apart cover res cost
    (by omega : 1 ≤ R/3)
  refine ⟨S,ds,fun a ha => (sh a ha).mono (Nat.div_mul_le_self R 3),?_⟩
  rw [H.gas,exp_le_exp] at bd
  let u := alphabet E * tanh J
  have up : 0 < u := mul_pos (by linarith [alphabet_ge E]) h.pos
  have lg : log u < 0 := log_neg up (h.half.trans_lt (by norm_num))
  have h1 : (R:ℝ) / 3 ≤ (↑(R/3 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 3)]
    exact_mod_cast (Nat.lt_mul_div_succ R (by decide : 0 < 3)).le.trans_eq (Nat.mul_comm _ _)
  have hl : u^(R/3+1) ≤ exp (-(-log u / 3) * R) := by
    rw [← exp_log (pow_pos up _),log_pow,exp_le_exp,neg_div,neg_neg,div_mul_eq_mul_div]
    rw [mul_comm (log u),mul_div_right_comm]
    exact mul_le_mul_of_nonpos_right h1 lg.le
  unfold decay
  change _ ≤ X + b*S.card + _ * (2*u^(R/3+1)) at bd
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (Fintype.card E:ℝ)*m by positivity)]

end IsingGraphCovers.Tetrahedron
