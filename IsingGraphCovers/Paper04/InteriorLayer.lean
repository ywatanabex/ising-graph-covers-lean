module
public import IsingGraphCovers.Paper04.Wings
public import IsingGraphCovers.Paper04.Envelope

/-! At the exact median, a layer of polynomial mass approaches the interior phase. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Finset
variable {J x : ℝ} {q : ℕ → ℝ}

def layerMass (J : ℝ) (n : ℕ) (q : ℝ) (h : ℕ) :=
  (covers J n).eventMass q (layer n h)

def share (n h : ℕ) := 1-(h:ℝ)/size n

private theorem sum_layers (J : ℝ) (n : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    ∑ h ∈ Icc 1 (n+1), layerMass J n a h * f (share n h) =
    ∑ w ∈ (complete n)ᶜ, (covers J n).prob a w * f (pair J n w).2 := by
  have mem (w) (hw : w ∈ (complete n)ᶜ) : missing n w ∈ Icc 1 (n+1) := by
    simp only [mem_compl,complete,layer,mem_filter,mem_univ,true_and] at hw
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hw,missing_le w⟩
  rw [← sum_fiberwise_of_maps_to mem]
  refine sum_congr rfl fun h hh => ?_
  have eq : ((complete n)ᶜ).filter (fun w => missing n w = h) = layer n h := by
    ext w
    simp only [complete,layer,mem_filter,mem_univ,mem_compl,true_and]
    have := (mem_Icc.mp hh).1
    omega
  rw [eq,layerMass,eventMass,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have bd : base.sheetCount w ≤ n+1 := by
    have b := (div_le_one (size_pos n)).mp (Graph.fraction_mem (tree 0) n w).2
    unfold size at b
    exact_mod_cast b
  rw [← (mem_filter.mp hw).2,share,missing,Nat.cast_sub bd,
    show (↑(n+1):ℝ) = size n from rfl,sub_div,div_self (size_pos n).ne',sub_sub_cancel]
  rfl

private theorem pick_layer (n : ℕ) (p d : ℕ → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hd : ∀ k, 0 ≤ d k)
    (h : ∑ k ∈ Icc 1 (n+1), p k = 1/2) :
    ∃ k ∈ Icc 1 (n+1), 1/(8*size n) ≤ p k ∧
      d k ≤ 4*∑ i ∈ Icc 1 (n+1), p i*d i := by
  let s := Icc 1 (n+1)
  let b := 1/(8*size n)
  let t := s.filter (fun i => b ≤ p i)
  have low : 1/4 < ∑ i ∈ t, p i := by
    have sm : ∑ i ∈ s \ t, p i ≤ ∑ _ ∈ s, b := by
      apply le_trans (b := ∑ _ ∈ s \ t, b)
      · refine sum_le_sum fun i hi => le_of_not_ge fun no =>
          (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,no⟩)
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ =>
        div_nonneg one_pos.le (mul_pos (by norm_num) (size_pos n)).le
    have e : ∑ _ ∈ s, b = 1/8 := by
      rw [sum_const,nsmul_eq_mul,show s.card = n+1 by simp [s]]
      have := size_pos n
      change size n * (1/(8*size n)) = _
      field_simp
    rw [e] at sm
    have z := sum_sdiff (f := p) (filter_subset (fun i => b ≤ p i) s)
    change ∑ i ∈ s, p i = 1/2 at h
    change ∑ i ∈ s \ t, p i + ∑ i ∈ t, p i = _ at z
    linarith
  have ne : t.Nonempty := by
    by_contra! no
    rw [no,sum_empty] at low
    norm_num at low
  obtain ⟨k,hk,best⟩ := exists_min_image t d ne
  refine ⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2,?_⟩
  have c : (∑ i ∈ t, p i)*d k ≤ ∑ i ∈ s, p i*d i := by
    rw [sum_mul]
    exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (best i hi) (hp i))).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => mul_nonneg (hp i) (hd i))
  change d k ≤ 4*∑ i ∈ s, p i*d i
  linarith [mul_le_mul_of_nonneg_right low.le (hd k)]

theorem Endpoint.interior_layer (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) :
    ∃ h : ℕ → ℕ, Tendsto (fun n => share n (h n)) atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, h n ≤ n+1 ∧ 1/(8*size n) ≤ layerMass J n (q n) (h n) := by
  let f := fun z : ℝ × ℝ => |z.2-x|
  let d := fun n => interiorMean J f n (q n)
  have lim : Tendsto d atTop (𝓝 0) := by
    have t := H.interior_window jump hq (u := q) (s := 0) (by simp)
      (f := f) (by unfold f; fun_prop)
    simpa [f,d] using t
  have ex (n : ℕ) : ∃ k, 1 ≤ n → k ≤ n+1 ∧ 1/(8*size n) ≤ layerMass J n (q n) k ∧
      |share n k-x| ≤ 2*d n := by
    by_cases hn : 1 ≤ n
    · have a : ∑ k ∈ Icc 1 (n+1), layerMass J n (q n) k = 1/2 := by
        have e := sum_layers J n (q n) (fun _ => 1)
        simp only [mul_one] at e
        rw [e]
        have s := sum_add_sum_compl (complete n) ((covers J n).prob (q n))
        rw [Ensemble.sum_prob] at s
        change mass J n (q n) + _ = 1 at s
        linarith [hq n hn]
      obtain ⟨k,hk,b,r⟩ := pick_layer n (layerMass J n (q n)) (fun i => |share n i-x|)
        (fun i => eventMass_nonneg ..) (fun _ => abs_nonneg _) a
      refine ⟨k,fun _ => ⟨(mem_Icc.mp hk).2,b,?_⟩⟩
      rw [sum_layers J n (q n) (fun y => |y-x|)] at r
      unfold d interiorMean f
      rw [hq n hn,show (1:ℝ)-1/2=1/2 by norm_num,one_div,div_inv_eq_mul]
      linarith
    exact ⟨0,fun h => (hn h).elim⟩
  choose h hh using ex
  refine ⟨h,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun n => 2*d n) atTop (𝓝 0) by simpa using lim.const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hh n hn).2.2
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨(hh n hn).1,(hh n hn).2.1⟩

end IsingGraphCovers.Tetrahedron
