module
public import IsingGraphCovers.Paper01.FirstTransition

/-! After the first crossing the degrees decrease strictly at every new
change of slope. This bounds the number of subsequent breakpoints. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}
namespace Types
variable (T : Types I)

def Active (t : ℝ) (i : I) := ∀ j, T.line t j ≤ T.line t i
def Crossing (t : ℝ) := ∃ i j, T.Active t i ∧ T.Active t j ∧ T.Δ i < T.Δ j

variable {T}

theorem ordered {t u : ℝ} {i j : I} (h : T.Active t i) (h' : T.Active u j) (lt : t < u) :
    T.Δ i ≤ T.Δ j := by
  have a := h j
  have b := h' i
  unfold line at a b
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith

theorem smaller {t u : ℝ} (ht : 0 < t) {i j k : I}
    (h : T.Active t i) (h' : T.Active u j) (hk : T.Δ j < T.Δ k) (lt : t < u) :
    T.d k < T.d i := by
  have a := h k
  unfold line fee at a
  have e := mul_lt_mul_of_pos_left ((ordered h h' lt).trans_lt hk) ht
  have hki : 1/(T.d i:ℝ) < 1/(T.d k:ℝ) := by linarith
  exact_mod_cast (one_div_lt_one_div (T.dp i) (T.dp k)).mp hki

theorem kink_bound {τ : ℝ} (ht : 0 < τ) {i : I} (h : T.Active τ i) (S : Finset ℝ)
    (hs : ∀ t ∈ S, τ < t ∧ T.Crossing t) : S.card ≤ T.d i - 1 := by
  let : Nonempty I := ⟨i⟩
  choose! j k hj hk hd using (fun t ht => (hs t ht).2)
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn (fun t => T.d (k t))
  · intro t h'
    exact Finset.mem_Ico.mpr ⟨T.degree _, smaller ht h (hj t h') (hd t h') (hs t h').1⟩
  intro t ht' u hu' eq
  rcases lt_trichotomy t u with a|a|a
  · exact ((smaller (ht.trans (hs t ht').1) (hk t ht') (hj u hu') (hd u hu') a).ne eq.symm).elim
  · exact a
  exact ((smaller (ht.trans (hs u hu').1) (hk u hu') (hj t ht') (hd t ht') a).ne eq).elim

theorem Boundary.attained {σ : ℝ} (H : T.Boundary σ) (gap : T.critical σ < σ) :
    ∃ i, T.Active (T.critical σ) i ∧ T.line (T.critical σ) i = 0 ∧
      ∀ j, T.line (T.critical σ) j = 0 → T.Δ j ≤ T.Δ i := by
  obtain ⟨u,hu,hu'⟩ := exists_between gap
  obtain ⟨s,hs,hs'⟩ := exists_between hu'
  obtain ⟨D,κ,hκ,bd⟩ := T.tail (H.2.1 s ⟨(H.pos.trans hu).trans hs,hs'⟩)
    (H.pos.trans hu).le hs
  have upper (i) := (T.break_even i).mpr (show T.critical σ ≤ T.ratio i from
    (min_le_right ..).trans (csInf_le T.bounded ⟨i,rfl⟩))
  have inside (i : I) (hi : T.ratio i < u) : i ∈ T.small D := by
    rw [mem_small]
    by_contra! hn
    linarith [bd u ⟨(H.pos.trans hu).le,le_rfl⟩ i hn,(T.profitable i).mpr hi]
  have lo (x : ℝ) (hx : T.critical σ < x) (hx' : x ≤ u) : ∃ i ∈ T.small D, T.ratio i < x := by
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (csInf_lt_iff T.bounded (show (range T.ratio).Nonempty from
      ⟨_,T.one,rfl⟩)).mp ((min_lt_iff.mp hx).resolve_left (hx'.trans hu'.le).not_gt)
    exact ⟨i,inside i (hi.trans_le hx'),hi⟩
  obtain ⟨i,hi,il⟩ := lo u hu le_rfl
  obtain ⟨j,hj,minimal⟩ := Finset.exists_min_image (T.small D) T.ratio ⟨i,hi⟩
  have j0 : T.line (T.critical σ) j = 0 := by
    apply le_antisymm (upper j)
    by_contra! hn
    have g := (lt_div_iff₀ (T.gain j)).mpr (sub_neg.mp hn)
    obtain ⟨k,hk,kl⟩ := lo _ g ((minimal i hi).trans il.le)
    exact kl.not_ge (minimal k hk)
  let A := (T.small D).filter fun i => T.line (T.critical σ) i = 0
  obtain ⟨k,hk,top⟩ := Finset.exists_max_image A T.Δ ⟨j,Finset.mem_filter.mpr ⟨hj,j0⟩⟩
  have e := (Finset.mem_filter.mp hk).2
  refine ⟨k,fun l => (upper l).trans_eq e.symm,e,fun l hl => top l (Finset.mem_filter.mpr ⟨?_,hl⟩)⟩
  apply inside
  rw [← profitable]
  unfold line at hl ⊢
  linarith [mul_lt_mul_of_pos_right hu (T.gain l)]

end Types
end IsingGraphCovers.PhaseDiagram
