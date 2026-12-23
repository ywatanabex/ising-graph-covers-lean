module
public import IsingGraphCovers.Paper04.Layers

/-! The finite coexistence center for the event that all sheets are tetrahedral. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Filter Ensemble Faces Residual
open scoped Classical Topology
variable {J : ℝ} {n : ℕ}

theorem Endpoint.deficit (H : Endpoint J) (w : Wiring E (n+1)) :
    3/8*(missing n w:ℝ) ≤ (1-X J n w)*size n ∧
    (1-X J n w)*size n ≤ (missing n w:ℝ) := by
  let T := tree 0
  let eqv : Wiring E (n+1) ≃ Wiring (Chord T) (n+1) × T.Potential (n+1) :=
    T.alignEquiv.trans (T.alignedEquiv.prodCongr (Equiv.refl _))
  obtain ⟨⟨t,g⟩,rfl⟩ := eqv.symm.surjective w
  let S := fixed t
  let h := n+1-S.card
  have hs : S.card + h = n+1 := Nat.add_sub_of_le (by simpa using S.card_le_univ)
  obtain ⟨v,hv⟩ := ext_surj (complement S) t (fun i hi => (mem_fixed ..).mp hi)
  have hn := (Graph.no_sheet_iff T v).mpr
    (Finset.mem_filter.mp ((exact_set _ _).mp (show fixed (extend (complement S) v) = S by
      rw [hv]))).2
  have he : 0 < base.excess (couplings J) 0 (P J) := H.cost.symm ▸ H.count.ha
  have e : X J n (eqv.symm (t,g)) * size n =
      S.card + units (couplings J) 0 T (P J) h v := by
    change base.normalized (couplings J) 0 (P J) n (base.relabel (liftTuple T t) g.val) * size n = _
    rw [Graph.normalized,Graph.coverZ_relabel,← Graph.normalized,← units_ratio,
      div_mul_cancel₀ _ (size_pos n).ne',← hv,units_extend _ _ _ _ he _ _ hs]
  have k : missing n (eqv.symm (t,g)) = h := by
    change n+1 - base.sheetCount (base.relabel (liftTuple T t) g.val) = _
    rw [Graph.sheet_relabel,Graph.sheet_tuple]
  have up : units (couplings J) 0 T (P J) h v ≤ 5/8 * h := by
    rw [units,div_le_iff₀ he,H.cost]
    exact (H.cap _ hn).trans_eq (by ring)
  have lo := (units_mem _ _ T _ H.count.unit h v).1
  have count : (S.card:ℝ) + h = size n := by unfold size; exact_mod_cast hs
  rw [k,sub_mul,one_mul,e]
  constructor <;> linarith

theorem Endpoint.top (H : Endpoint J) (w : Wiring E (n+1)) :
    w ∈ complete n ↔ X J n w = 1 := by
  have d := H.deficit w
  rw [complete,layer,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · intro h
    have a := d.2
    rw [h,Nat.cast_zero] at a
    exact le_antisymm (H.count.unit n w).2 (by nlinarith [size_pos n])
  intro h
  have a := d.1
  rw [h] at a
  have : (missing n w:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (missing n w)]
  exact_mod_cast this

theorem Endpoint.mass_zero_lt (H : Endpoint J) (hn : 1 ≤ n) : mass J n 0 < 1/2 := by
  have b : 2 ≤ (n+1).factorial :=
    (show 2 ≤ n+1 by omega).trans (Nat.self_le_factorial _)
  rw [H.mass_zero]
  exact (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) < denom 3 (n+1) by
      unfold denom
      exact_mod_cast (show 2 < (n+1).factorial ^ 3 from
        lt_of_lt_of_le (show 2 < 2^3 by decide) (Nat.pow_le_pow_left b 3))))

theorem Endpoint.separate (H : Endpoint J) (hn : 1 ≤ n) :
    (complete n).Nonempty ∧ ((complete n)ᶜ).Nonempty ∧
    ∀ i ∈ complete n, ∀ j ∈ (complete n)ᶜ,
      log ((covers J n).Z j) < log ((covers J n).Z i) := by
  refine ⟨?_,?_,?_⟩
  · by_contra e
    have a := H.mass_pos n 0
    simp [mass,eventMass,Finset.not_nonempty_iff_eq_empty.mp e] at a
  · by_contra e
    have a := H.mass_zero_lt hn
    have b := (covers J n).eventMass_add_compl (complete n) 0
    rw [Finset.not_nonempty_iff_eq_empty.mp e,show (covers J n).eventMass 0 ∅ = 0 by
      simp [eventMass]] at b
    unfold mass at a
    linarith
  intro i hi j hj
  have lt := lt_of_le_of_ne (H.count.unit n j).2
    (mt (H.top j).mpr (Finset.mem_compl.mp hj))
  rw [logZ_eq,logZ_eq,H.count.pressure,H.count.pressure,(H.top i).mp hi]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left lt H.count.ha) _) (size_pos n)

theorem Endpoint.strict (H : Endpoint J) (hn : 1 ≤ n) : StrictMono (mass J n) := by
  obtain ⟨a,b,c⟩ := H.separate hn
  exact (covers J n).strictMono_eventMass a b c

theorem Endpoint.unique (H : Endpoint J) (hn : 1 ≤ n) : ∃! q, mass J n q = 1/2 := by
  obtain ⟨a,b,c⟩ := H.separate hn
  exact (covers J n).half_center a b c

/-- Index n means M = n+1 sheets. There is no median at M = 1. -/
def Exact (J : ℝ) (q : ℕ → ℝ) := ∀ n, 1 ≤ n → mass J n (q n) = 1/2

theorem Endpoint.centers (H : Endpoint J) : ∃ q, Exact J q := by
  refine ⟨fun n => if h : 1 ≤ n then (H.unique h).exists.choose else 0,?_⟩
  intro n hn
  simp only [dite_eq_left hn]
  exact (H.unique hn).exists.choose_spec

theorem Endpoint.center_pos (H : Endpoint J) {q : ℕ → ℝ} (hq : Exact J q) (hn : 1 ≤ n) :
    0 < q n := (H.strict hn).lt_iff_lt.mp ((H.mass_zero_lt hn).trans_eq (hq n hn).symm)

end IsingGraphCovers.Tetrahedron
