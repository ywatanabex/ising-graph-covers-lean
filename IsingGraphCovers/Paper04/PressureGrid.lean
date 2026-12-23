module
public import IsingGraphCovers.Paper01.Strip

/-! Pressure selection on an interval gives uniform concentration over
all real tilts. Only finitely many interior pressures are used at each
resolution. The location of the concentrating interval may move. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Real
open scoped Classical Topology

variable {X : ℕ → Type} [∀ n, Fintype (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {a b : ℝ}

/-- The limiting support is inside [a,b], and each interior value can
be selected up to arbitrarily small fixed error at large sizes. -/
structure SelectableInterval (B : ∀ n, Ensemble (n+1) (X n)) (a b : ℝ) : Prop where
  support : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ i, (B n).pressure i ∈ Ioc (a-δ) (b+δ)
  select : ∀ p ∈ Ioo a b, ∀ δ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∃ q : ℝ,
    (B n).eventMass q ((B n).region (Iic (p-δ))) < η ∧
    (B n).eventMass q ((B n).region (Ioi (p+δ))) < η

namespace SelectableInterval
variable [∀ n, Nonempty (X n)] {δ η : ℝ}

private theorem split (H : SelectableInterval B a b) (hd : 0 < δ) (he : 0 < η) (p : ℝ) :
    ∀ᶠ n in atTop, ∀ q : ℝ,
      (B n).eventMass q ((B n).region (Iic (p-δ))) < η ∨
      (B n).eventMass q ((B n).region (Ioi (p+δ))) < η := by
  by_cases l : a < p
  · by_cases r : p < b
    · filter_upwards [H.select p ⟨l,r⟩ δ hd η he] with n hn q
      obtain ⟨t,lo,hi⟩ := hn
      rcases le_total q t with h|h
      · exact Or.inr (((B n).cut_mono (p+δ) h).trans_lt hi)
      left
      have co (s : ℝ) := (B n).eventMass_add_compl ((B n).region (Ioi (p-δ))) s
      simp_rw [compl_upper] at co
      have m := (B n).cut_mono (p-δ) h
      dsimp only at m
      linarith [co q,co t]
    filter_upwards [H.support δ hd] with n hn q
    right
    have e : (B n).region (Ioi (p+δ)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      exact (mem_Ioi.mp ((B n).mem_region.mp hi)).not_ge
        ((hn i).2.trans (add_le_add_left (not_lt.mp r) _))
    simpa [e,eventMass] using he
  filter_upwards [H.support δ hd] with n hn q
  left
  have e : (B n).region (Iic (p-δ)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    exact (hn i).1.not_ge ((mem_Iic.mp ((B n).mem_region.mp hi)).trans
      (show p-δ ≤ a-δ by linarith))
  simpa [e,eventMass] using he

/-- Take the first mesh point with small upper tail. At its predecessor
the lower tail must be small, by monotonicity about a selecting tilt. -/
theorem uniform (H : SelectableInterval B a b) (hd : 0 < δ) (he : 0 < η) :
    ∀ᶠ n in atTop, ∀ q : ℝ, ∃ p : ℝ, ∃ S : Finset (X n),
      (∀ i ∉ S, |(B n).pressure i-p| ≤ 2*δ) ∧ (B n).eventMass q S < 2*η := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/δ)
  let grid (k : ℕ) := a+k*δ
  have mesh : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, ∀ q : ℝ,
      (B n).eventMass q ((B n).region (Iic (grid k-δ))) < η ∨
      (B n).eventMass q ((B n).region (Ioi (grid k+δ))) < η :=
    (eventually_all_finset _).mpr fun k _ => H.split hd he (grid k)
  filter_upwards [mesh,H.support δ hd] with n hm hn q
  let small (k : ℕ) := (B n).eventMass q ((B n).region (Ioi (grid k+δ))) < η
  have last : small N := by
    have e : (B n).region (Ioi (grid N+δ)) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have h := mem_Ioi.mp ((B n).mem_region.mp hi)
      unfold grid at h
      linarith [(hn i).2,(div_lt_iff₀ hd).mp hN]
    unfold small
    simpa [e,eventMass] using he
  have ex : ∃ k, small k := ⟨N,last⟩
  obtain ⟨k,hk,hl,hmin⟩ : ∃ k, small k ∧ k ≤ N ∧ ∀ i < k, ¬ small i :=
    ⟨Nat.find ex,Nat.find_spec ex,Nat.find_le last,fun _ => Nat.find_min ex⟩
  have low : (B n).eventMass q ((B n).region (Iic (grid k-2*δ))) < η := by
    cases k with
    | zero =>
      have e : (B n).region (Iic (grid 0-2*δ)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        have h := mem_Iic.mp ((B n).mem_region.mp hi)
        simp [grid] at h
        linarith [(hn i).1]
      simpa [e,eventMass] using he
    | succ k =>
      rw [show grid (k+1)-2*δ = grid k-δ by unfold grid; push_cast; ring]
      exact (hm k (Finset.mem_range.mpr hl) q).resolve_right (hmin k (Nat.lt_succ_self k))
  let L := (B n).region (Iic (grid k-2*δ))
  let U := (B n).region (Ioi (grid k+δ))
  refine ⟨grid k,L ∪ U,?_,?_⟩
  · intro i hi
    have l : grid k-2*δ < (B n).pressure i := lt_of_not_ge fun t =>
      hi (Finset.mem_union_left U ((B n).mem_region.mpr (mem_Iic.mpr t)))
    have r : (B n).pressure i ≤ grid k+δ := le_of_not_gt fun t =>
      hi (Finset.mem_union_right L ((B n).mem_region.mpr (mem_Ioi.mpr t)))
    rw [abs_le]
    constructor <;> linarith
  · have sum := add_lt_add low (show (B n).eventMass q U < η from hk)
    rw [← two_mul] at sum
    apply lt_of_le_of_lt _ sum
    change (B n).eventMass q (L ∪ U) ≤ (B n).eventMass q L + (B n).eventMass q U
    unfold eventMass
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right ((B n).eventMass_nonneg q (L ∩ U))

theorem strip (H : SelectableInterval B a b) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ z : ℂ, size n * |z.im| ≤ A → (B n).replica z ≠ 0 := by
  let δ := π / (8*A)
  have hd : 0 < δ := by unfold δ; positivity
  have hR : A * (2*δ) < π/2 := by
    unfold δ
    field_simp
    linarith [pi_pos]
  have hcos := cos_pos_of_mem_Ioo (show A*(2*δ) ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [mul_pos hA hd,pi_pos],hR⟩)
  filter_upwards [H.uniform hd (div_pos hcos (by norm_num : (0:ℝ) < 4))] with n hn z hz
  obtain ⟨p,S,close,small⟩ := hn z.re
  apply (B n).arc_exclusion (b := A) _ hR S close (by linarith)
  rw [abs_mul,Nat.abs_cast]
  exact hz

end SelectableInterval
end IsingGraphCovers.Ensemble
