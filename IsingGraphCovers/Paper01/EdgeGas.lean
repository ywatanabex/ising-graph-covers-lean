module
public import IsingGraphCovers.Paper01.EvenWitness

/-! The finite even-subgraph sum for positive, possibly unequal edge couplings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

open Finset CycleLift Circuit Bethe
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {J : E → ℝ}

def weight (J : E → ℝ) (A : Finset E) := ∏ e ∈ A, tanh (J e)

omit [Fintype E] [DecidableEq E] in
theorem weight_pos (hJ : ∀ e, 0 < tanh (J e)) (A : Finset E) : 0 < weight J A :=
  prod_pos fun e _ => hJ e

omit [DecidableEq E] in
theorem weighted (w : Wiring E m) (J : E → ℝ) :
    exp (G.gain J 0 (zeroFieldTree G J) w) =
      ∑ A ∈ univ.filter (IsEven (G.lift w)), weight (fun e => J e.1) A := by
  have eq : G.coverZ J 0 w = (G.lift w).Z (fun e => J e.1) 0 := rfl
  have pref : exp (m * zeroFieldTree G J) =
      2 ^ Fintype.card (V × Fin m) * ∏ e : E × Fin m, cosh (J e.1) := by
    rw [zeroFieldTree,mul_add,exp_add,← mul_assoc,mul_comm (m:ℝ) (Fintype.card V:ℝ),
      ← Nat.cast_mul,Fintype.card_prod,Fintype.card_fin,exp_natCast_mul,exp_log (by norm_num),
      exp_natCast_mul,exp_sum,Fintype.prod_prod_type_right]
    simp only [exp_log (cosh_pos _),prod_const,card_univ,Fintype.card_fin]
  rw [Graph.gain,exp_sub,exp_log (G.coverZ_pos ..),eq,Z_highTemp,sum_filter,← pref,
    mul_div_cancel_left₀ _ (exp_pos _).ne']
  rfl

omit [DecidableEq E] in
theorem weight_upper {x : ℝ} (lo : ∀ e, 0 < tanh (J e)) (up : ∀ e, tanh (J e) ≤ x)
    (w : Wiring E m) :
    exp (G.gain J 0 (zeroFieldTree G J) w) ≤ gas (G.lift w) x := by
  have eq : gas (G.lift w) x = ∑ A ∈ univ.filter (IsEven (G.lift w)), x^A.card := by
    unfold gas
    congr 2
  rw [weighted,eq]
  refine Finset.sum_le_sum fun A _ => ?_
  change (∏ e ∈ A, tanh (J e.1)) ≤ _
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun e _ => (lo e.1).le) (fun e _ => up e.1)

theorem strict_warm (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (lo : ∀ e, 0 < tanh (J e)) : Strict G J 0 (zeroFieldTree G J) := by
  intro m w conn
  obtain ⟨⟨_,i⟩⟩ := conn.nonempty
  obtain ⟨A,ha,hA⟩ := lifted_even hc hr w (Nat.zero_lt_of_lt i.isLt)
  apply sub_pos.mp
  rw [← one_lt_exp_iff,show log _ - _ = G.gain J 0 (zeroFieldTree G J) w from rfl,weighted]
  have sub : ({∅,A} : Finset (Finset (E × Fin m))) ⊆ univ.filter (IsEven (G.lift w)) := by
    intro B hb
    apply (mem_filter_univ _).mpr
    rcases mem_insert.mp hb with he|he
    · subst B
      simp [IsEven,degree]
    rwa [mem_singleton.mp he]
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset_of_nonneg (f := weight (fun e : E × Fin m => J e.1)) sub
    (fun a _ _ => (weight_pos (fun e : E × Fin m => lo e.1) a).le))
  rw [sum_pair (Ne.symm ha.ne_empty),show weight (fun e : E × Fin m => J e.1) ∅ = 1 by simp [weight]]
  exact lt_add_of_pos_right _ (weight_pos (fun e : E × Fin m => lo e.1) _)

omit [DecidableEq E] in
theorem weight_copies (lo : ∀ e, 0 < tanh (J e)) (w : Wiring E m)
    {A : Finset E} (ha : A.Nonempty) (hA : IsEven G A) (hw : ∀ e ∈ A, w e = 1) :
    m * log (1 + weight J A) ≤ G.gain J 0 (zeroFieldTree G J) w := by
  have a := weight_pos lo A
  rw [← exp_le_exp,exp_natCast_mul,exp_log (by positivity),weighted]
  have eq : (1 + weight J A)^m = ∏ _ : Fin m, (1 + weight J A) := by simp
  rw [eq,prod_one_add]
  refine sum_le_sum_of_injOn (fun S => A ×ˢ S) ?_ ?_ ?_
    (fun a _ _ => (weight_pos (fun e : E × Fin m => lo e.1) a).le)
  · intro S _ U _ e
    obtain ⟨d,hd⟩ := ha
    ext i
    have h := Finset.ext_iff.mp e (d,i)
    simpa [hd] using h
  · intro C hC
    obtain ⟨S,_,rfl⟩ := mem_image.mp hC
    exact (mem_filter_univ _).mpr (copies w hA hw S)
  intro S _
  simp only [weight,prod_product_right,le_refl]

end IsingGraphCovers.Orbits
