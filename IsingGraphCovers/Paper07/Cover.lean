module

public import IsingGraphCovers.Paper07.Core

/-! Cover transfer of the weak-coupling supersolution. See
`Spectral` for its construction from the radius bound. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Finset

variable {V E : Type} (G : Graph V E) [Fintype E] [DecidableEq V]

/-- At a prescribed head sheet, forward darts use the inverse wiring. -/
def incomingEquiv {M : ℕ} (w : Wiring E M) (x : V × Fin M) :
    ↥(incoming (G.lift w) x) ≃ ↥(incoming G x.1) where
  toFun d := ⟨(d.val.1.1, d.val.2), by
    obtain ⟨⟨⟨e,i⟩,s⟩,h⟩ := d
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases s <;> simpa [head, Graph.lift] using
      congrArg Prod.fst (mem_filter.mp h).2⟩
  invFun d := ⟨((d.val.1, if d.val.2 then x.2 else (w d.val.1).symm x.2), d.val.2), by
    obtain ⟨⟨e,s⟩,h⟩ := d
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have he := (mem_filter.mp h).2
    cases x
    cases s <;> simp [head, Graph.lift] at he ⊢ <;> exact he⟩
  left_inv := by
    rintro ⟨⟨⟨e,i⟩,s⟩,h⟩
    have hi := congrArg Prod.snd (mem_filter.mp h).2
    apply Subtype.ext
    cases s <;> simp [head, Graph.lift] at hi <;> simp [← hi]
  right_inv := by rintro ⟨⟨e,s⟩,h⟩; rfl

theorem incoming_card_lift {M : ℕ} (w : Wiring E M) (x : V × Fin M) :
    (incoming (G.lift w) x).card = (incoming G x.1).card := by
  simpa using Fintype.card_congr (incomingEquiv G w x)

theorem weak_lift [DecidableEq E] {t : E → ℝ} (hw : Weak G t) {M : ℕ} (w : Wiring E M) :
    Weak (G.lift w) (fun e => t e.1) := by
  obtain ⟨p,hp,h⟩ := hw
  refine ⟨fun x => p x.1, fun x => hp x.1, fun x => ?_⟩
  apply lt_of_eq_of_lt _ (h x.1)
  rw [← sum_coe_sort, ← sum_coe_sort (incoming G x.1)]
  apply Fintype.sum_equiv (incomingEquiv G w x)
  rintro ⟨⟨⟨e,i⟩,s⟩,hd⟩
  cases s <;> rfl

theorem weak_of_degree_le {D : ℕ} {t : E → ℝ}
    (hD : ∀ v, (incoming G v).card ≤ D)
    (ht : ∀ e, 0 ≤ t e) (hb : ∀ e, (D + 1 : ℝ) * t e < 1) : Weak G t := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun v => ?_⟩
  by_cases hv : (incoming G v).Nonempty
  · have hc : ((incoming G v).card : ℝ) ≤ D := by exact_mod_cast hD v
    have hd : 0 < (D : ℝ) := by exact_mod_cast hv.card_pos.trans_le (hD v)
    calc
      _ < ∑ _d ∈ incoming G v, (1 : ℝ) / D := by
        apply sum_lt_sum_of_nonempty hv
        intro d _
        have h := hb d.1
        have hl : t d.1 < 1 := by nlinarith [ht d.1]
        have hp : 0 < 1 - t d.1 ^ 2 := by nlinarith [ht d.1]
        unfold edgeWeight
        rw [div_lt_div_iff₀ hp hd]
        nlinarith [mul_lt_mul_of_pos_right h (show 0 < 1 + t d.1 by linarith [ht d.1])]
      _ ≤ 1 := by simp only [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
                  exact (div_le_one hd).mpr hc
  · simp [not_nonempty_iff_eq_empty.mp hv]

end IsingGraphCovers.PaperVII
