module
public import IsingGraphCovers.Paper01.WiringLaw
public import IsingGraphCovers.Common.TreeGauge

/-! Paper I, §4. Partition tuples of permutations by their exact common fixed set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

variable {D : Type} {M m : ℕ} {S : Finset (Fin M)}

def complement (S : Finset (Fin M)) : Fin (M-S.card) ≃ {i // i ∉ S} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe])).symm

def extend (e : Fin m ≃ {i // i ∉ S}) (t : Wiring D m) : Wiring D M :=
  fun d => (t d).extendDomain e

theorem on_set (e : Fin m ≃ {i // i ∉ S}) (t : Wiring D m)
    (d : D) {i} (hi : i ∈ S) : extend e t d i = i :=
  Equiv.Perm.extendDomain_apply_not_subtype _ _ (not_not.mpr hi)

theorem on_rest (e : Fin m ≃ {i // i ∉ S}) (t : Wiring D m)
    (d : D) (i : Fin m) : extend e t d (e i) = e (t d i) :=
  Equiv.Perm.extendDomain_apply_image _ _ _

theorem ext_inj (e : Fin m ≃ {i // i ∉ S}) :
    Function.Injective (extend (D := D) e) := by
  intro u t h
  funext d
  apply Equiv.ext
  intro i
  apply e.injective
  apply Subtype.ext
  rw [← on_rest, h, on_rest]

theorem ext_surj (e : Fin m ≃ {i // i ∉ S}) (w : Wiring D M)
    (hw : ∀ i ∈ S, ∀ d, w d i = i) : ∃ t, extend e t = w := by
  have hp (d : D) (i : Fin M) : w d i ∉ S ↔ i ∉ S := by
    apply not_congr
    exact ⟨fun h => (w d).injective (hw _ h d) ▸ h, fun h => by rw [hw i h d]; exact h⟩
  let t : Wiring D m := fun d => e.permCongr.symm ((w d).subtypePerm (hp d))
  refine ⟨t, ?_⟩
  funext d
  ext i
  by_cases hi : i ∈ S
  · rw [on_set e t d hi, hw i hi d]
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  rw [← show (e j).val = i from congrArg Subtype.val hj, on_rest]
  simp [t, Equiv.permCongr, Equiv.Perm.subtypePerm]

variable [Fintype D] [DecidableEq D]

def fixed (w : Wiring D M) := Finset.univ.filter fun i => ∀ d, w d i = i
def free (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :=
  Finset.univ.filter fun w : Wiring D m => fixed w = ∅

omit [DecidableEq D] in
@[simp] theorem mem_fixed (w : Wiring D M) (i) : i ∈ fixed w ↔ ∀ d, w d i = i := by
  simp [fixed]

theorem exact_set (e : Fin m ≃ {i // i ∉ S}) (t : Wiring D m) :
    fixed (extend e t) = S ↔ t ∈ free D m := by
  have rest (i : Fin m) : (e i).val ∈ fixed (extend e t) ↔ i ∈ fixed t := by
    simp only [mem_fixed, on_rest, Subtype.val_inj, Equiv.apply_eq_iff_eq]
  simp only [free, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      (e i).property (by have a := (rest i).mpr hi; rw [h] at a; exact a)
  intro h
  ext i
  refine ⟨fun hi => ?_, fun hi => (mem_fixed ..).mpr fun d => on_set _ _ _ hi⟩
  by_contra hn
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hn⟩
  have : j ∈ fixed t := (rest j).mp (by rw [hj]; exact hi)
  simp [h] at this

def denom (r M : ℕ) : ℝ := (M.factorial : ℝ)^r
theorem denom_pos (r M : ℕ) : 0 < denom r M := by
  unfold denom
  exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _

def mean (A : Finset (Wiring D M)) (f : Wiring D M → ℝ) :=
  (∑ t ∈ A, f t) / denom (Fintype.card D) M

def weight (r M l : ℕ) := (M.choose l : ℝ) * denom r (M-l) / denom r M

theorem decompose (f : Wiring D M → ℝ) (g : ∀ l, Wiring D (M-l) → ℝ)
    (hf : ∀ S : Finset (Fin M), ∀ t, f (extend (complement S) t) = g S.card t) :
    mean Finset.univ f = ∑ l ∈ Finset.range (M+1),
      weight (Fintype.card D) M l * mean (free D (M-l)) (g l) := by
  classical
  have one (S : Finset (Fin M)) :
      (∑ w : Wiring D M with fixed w = S, f w) =
        ∑ t ∈ free D (M-S.card), g S.card t := by
    symm
    refine Finset.sum_bij (fun t _ => extend (complement S) t)
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (exact_set ..).mpr ht⟩)
      (fun _ _ _ _ h => ext_inj _ h) ?_ (fun t _ => (hf S t).symm)
    intro w hw
    have he := (Finset.mem_filter.mp hw).2
    obtain ⟨t,rfl⟩ := ext_surj (complement S) w
      (fun i hi => (mem_fixed ..).mp (he.symm ▸ hi))
    exact ⟨t,(exact_set ..).mp he,rfl⟩
  have sub (S : Finset (Fin M)) (_ : S ∈ Finset.univ) :
      S.card ∈ Finset.range (M+1) := by simpa using S.card_le_univ
  unfold mean
  rw [← Finset.sum_fiberwise _ fixed, ← Finset.sum_fiberwise_of_maps_to sub, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  have card : (Finset.univ.filter fun S : Finset (Fin M) => S.card = l).card =
      M.choose l := by rw [← Fintype.card_subtype, Fintype.card_finset_len, Fintype.card_fin]
  rw [Finset.sum_congr rfl (g := fun _ => ∑ t ∈ free D (M-l), g l t)
    (fun S hS => by rw [one, (Finset.mem_filter.mp hS).2]), Finset.sum_const, card,
    nsmul_eq_mul, weight]
  have := denom_pos (Fintype.card D) (M-l)
  field_simp

theorem fixed_card (D : Type) [Fintype D] [DecidableEq D] (S : Finset (Fin M)) :
    (Finset.univ.filter fun w : Wiring D M => S ⊆ fixed w).card =
      (M-S.card).factorial ^ Fintype.card D := by
  rw [← Wiring.count, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun t _ => extend (complement S) t)
    (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hi =>
      (mem_fixed ..).mpr fun d => on_set _ _ _ hi⟩) (fun _ _ _ _ h => ext_inj _ h) ?_
  intro w hw
  obtain ⟨t,rfl⟩ := ext_surj (complement S) w fun i hi =>
    (mem_fixed ..).mp ((Finset.mem_filter.mp hw).2 hi)
  exact ⟨t,Finset.mem_univ _,rfl⟩

theorem free_half (hr : 2 ≤ Fintype.card D) (hm : 2 ≤ m) :
    1/2 ≤ mean (free D m) (fun _ => 1) := by
  let r := Fintype.card D
  let A := fun i : Fin m => Finset.univ.filter fun w : Wiring D m => {i} ⊆ fixed w
  have bound : (Finset.univ.biUnion A).card ≤ m * (m-1).factorial ^ r := by
    refine Finset.card_biUnion_le.trans ?_
    simp only [A, fixed_card, Finset.card_singleton]
    simp [r]
  have sub : (Finset.univ : Finset (Wiring D m)) ⊆ free D m ∪ Finset.univ.biUnion A := by
    intro w _
    by_cases h : fixed w = ∅
    · simp [free,h]
    obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_subset_iff.mpr hi⟩⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_univ, Wiring.count] at h
  have double : 2 * (m * (m-1).factorial ^ r) ≤ m.factorial ^ r := by
    have eq : m.factorial = m * (m-1).factorial := by
      cases m with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    rw [eq, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right m hm).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) hr))
  have nat : m.factorial ^ r ≤ (free D m).card * 2 := by change m.factorial ^ r ≤ _ at h; omega
  rw [mean, div_le_div_iff₀ (by norm_num) (denom_pos ..)]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,denom]
  exact_mod_cast nat

end IsingGraphCovers.Residual
