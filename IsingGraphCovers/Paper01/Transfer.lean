module
public import IsingGraphCovers.Paper01.Peaks
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble.Peaks
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {c : ℕ → ℝ} {l h θ : ℝ}

/-- Even a tilt depending arbitrarily on the sample size cannot make an
intermediate pressure in a fixed compact set typical. -/
theorem avoid (H : Peaks B c l h) {K : Set ℝ} (hK : IsCompact K) (hk : K ⊆ Ioo l h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ q : ℝ,
      (B n).eventMass q ((B n).region K) ≤ exp (size n * (-δ)) := by
  rcases K.eq_empty_or_nonempty with he | hn
  · refine ⟨1, one_pos, Eventually.of_forall fun n q => ?_⟩
    simp [he, region, eventMass, (exp_pos _).le]
  obtain ⟨a,ha,hmin⟩ := hK.exists_isMinOn hn (show ContinuousOn id K from continuous_id.continuousOn)
  obtain ⟨b,hb,hmax⟩ := hK.exists_isMaxOn hn (show ContinuousOn id K from continuous_id.continuousOn)
  let d := min (a-l) (h-b)
  have hd : 0 < d := lt_min (sub_pos.mpr (hk ha).1) (sub_pos.mpr (hk hb).2)
  have sides {x : ℝ} (hx : x ∈ K) : d ≤ x-l ∧ d ≤ h-x :=
    ⟨(min_le_left ..).trans (sub_le_sub (show a ≤ x from hmin hx) le_rfl),
     (min_le_right ..).trans (sub_le_sub le_rfl (show x ≤ b from hmax hx))⟩
  obtain ⟨δ,hδ,out⟩ := H.far d hd
  have u := half_pos hδ
  refine ⟨δ/2, u, ?_⟩
  filter_upwards [out,H.near l (.inl rfl) d hd _ u,H.near h (.inr rfl) d hd _ u]
    with n hn hl hh q
  have small : (B n).eventMass (c n) ((B n).region K) ≤ exp (size n * (-δ)) := by
    apply le_trans _ hn
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ((B n).prob_pos ..).le)
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := sides ((B n).mem_region.mp hi)
    exact (B n).mem_region.mpr ⟨hi₁.trans (le_abs_self _), by linarith [neg_le_abs ((B n).pressure i-h)]⟩
  rcases le_total q (c n) with hq|hq
  · refine (B n).upper_exp small hl (D := 0) ?_ (by linarith)
    intro i hi j hj
    have hj' := (abs_lt.mp (show |(B n).pressure j-l| < d from (B n).mem_region.mp hj)).2
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq)
      (by linarith [(sides ((B n).mem_region.mp hi)).1])
  · refine (B n).upper_exp small hh (D := 0) ?_ (by linarith)
    intro i hi j hj
    have hj' := (abs_lt.mp (show |(B n).pressure j-h| < d from (B n).mem_region.mp hj)).1
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq)
      (by linarith [(sides ((B n).mem_region.mp hi)).2])

theorem concentrate (H : Peaks B c l h) {q : ℕ → ℝ}
    (hq : Tendsto (fun n => q n - c n) atTop (𝓝 0)) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => (B n).eventMass (q n)
      ((B n).region {x | d ≤ |x-l| ∧ d ≤ |x-h|})) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := H.bounded
  obtain ⟨δ,hδ,out⟩ := H.far d hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_decay (half_pos hδ))
    (Eventually.of_forall fun _ => eventMass_nonneg ..)
  have close := (hq.abs.mul_const (2*C)).eventually
    (gt_mem_nhds (show |(0:ℝ)| * (2*C) < δ/2 by simpa using half_pos hδ))
  filter_upwards [out,close] with n hn hu
  have one : exp (size n * 0) ≤ (B n).eventMass (c n) Finset.univ := by simp [mass_univ]
  refine (B n).upper_exp hn one (D := δ/2) ?_ (by linarith)
  intro i _ j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (show |(B n).pressure i| + |(B n).pressure j| ≤ 2*C by linarith [hb n i,hb n j]))
      (abs_nonneg _)).trans hu.le

/-- The two sides straddle 1/2 at any fixed positive distance from c. -/
theorem bracket (H : Peaks B c l h) (ht : θ ∈ Ioo l h) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n in atTop,
      (B n).eventMass (c n-s) ((B n).region (Ioi θ)) < 1/2 ∧
      1/2 < (B n).eventMass (c n+s) ((B n).region (Ioi θ)) := by
  classical
  let d := min (θ-l) (h-θ) / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  have hp := half_pos (mul_pos hs hd)
  filter_upwards [H.near l (.inl rfl) d hd _ hp,H.near h (.inr rfl) d hd _ hp,
    (exp_decay hp).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with n hl hh hu
  have one (S : Finset (X n)) : (B n).eventMass (c n) S ≤ exp (size n * 0) := by
    simpa using (B n).eventMass_le_one (c n) S
  constructor
  · refine lt_of_le_of_lt ((B n).upper_exp (one _) hl (D := -(s*d)) ?_ (by linarith)) hu
    intro i hi j hj
    have a := mem_Ioi.mp ((B n).mem_region.mp hi)
    have b := (abs_lt.mp (show |(B n).pressure j-l| < d from (B n).mem_region.mp hj)).2
    have gap : d ≤ (B n).pressure i - (B n).pressure j := by
      unfold d at *
      linarith [min_le_left (θ-l) (h-θ)]
    nlinarith [mul_le_mul_of_nonneg_left gap hs.le]
  · have small : (B n).eventMass (c n+s) ((B n).region (Iic θ)) < 1/2 := by
      refine lt_of_le_of_lt ((B n).upper_exp (one _) hh (D := -(s*d)) ?_ (by linarith)) hu
      intro i hi j hj
      have a := mem_Iic.mp ((B n).mem_region.mp hi)
      have b := (abs_lt.mp (show |(B n).pressure j-h| < d from (B n).mem_region.mp hj)).1
      have gap : d ≤ (B n).pressure j - (B n).pressure i := by
        unfold d at *
        linarith [min_le_right (θ-l) (h-θ)]
      nlinarith [mul_le_mul_of_nonneg_left gap hs.le]
    have both := (B n).eventMass_add_compl ((B n).region (Ioi θ)) (c n+s)
    rw [compl_upper] at both
    linarith


/-- The threshold event eventually has positive mass on both sides. -/
theorem strict (H : Peaks B c l h) (ht : θ ∈ Ioo l h) :
    ∀ᶠ n in atTop, StrictMono (fun q => (B n).eventMass q ((B n).region (Ioi θ))) := by
  classical
  filter_upwards [H.bracket ht one_pos] with n hn
  let S := (B n).region (Ioi θ)
  have ne (T : Finset (X n)) (p : ℝ) (hp : 1/2 < (B n).eventMass p T) : T.Nonempty := by
    by_contra ht'
    rw [Finset.not_nonempty_iff_eq_empty.mp ht', eventMass, Finset.sum_empty] at hp
    norm_num at hp
  have hS := ne S _ hn.2
  have hT : Sᶜ.Nonempty := ne _ (c n-1) (by
    have := (B n).eventMass_add_compl S (c n-1)
    unfold S at *
    linarith [hn.1])
  refine (B n).strictMono_eventMass hS hT ?_
  intro i hi j hj
  rw [(B n).logZ_eq, (B n).logZ_eq]
  change j ∈ ((B n).region (Ioi θ))ᶜ at hj
  rw [compl_upper, mem_region, mem_Iic] at hj
  exact mul_lt_mul_of_pos_left (hj.trans_lt (mem_Ioi.mp ((B n).mem_region.mp hi))) (size_pos n)

def Half (B : ∀ n, Ensemble (n+1) (X n)) (θ : ℝ) (q : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, (B n).eventMass (q n) ((B n).region (Ioi θ)) = 1/2

theorem unique (H : Peaks B c l h) (ht : θ ∈ Ioo l h) :
    ∀ᶠ n in atTop, ∃! q, (B n).eventMass q ((B n).region (Ioi θ)) = 1/2 := by
  filter_upwards [H.strict ht,H.bracket ht one_pos] with n hm hn
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc (show c n-1 ≤ c n+1 by linarith)
    ((B n).continuous_eventMass ((B n).region (Ioi θ))).continuousOn
    (show (1/2 : ℝ) ∈ Icc _ _ from ⟨hn.1.le,hn.2.le⟩)
  exact ⟨q,hq,fun _ hr => hm.injective (hr.trans hq.symm)⟩

theorem centers (H : Peaks B c l h) (ht : θ ∈ Ioo l h) : ∃ q, Half B θ q := by
  classical
  let F := fun n q => (B n).eventMass q ((B n).region (Ioi θ)) = 1/2
  refine ⟨fun n => if h : ∃ q, F n q then h.choose else 0, ?_⟩
  unfold Half
  filter_upwards [H.unique ht] with n hn
  rw [dite_eq_left hn.exists]
  exact hn.exists.choose_spec

theorem location (H : Peaks B c l h) (ht : θ ∈ Ioo l h) {q : ℕ → ℝ} (hq : Half B θ q) :
    Tendsto (fun n => q n - c n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun s hs => ?_
  filter_upwards [H.strict ht,H.bracket ht hs,hq] with n hm hn he
  have lo : c n-s < q n := hm.lt_iff_lt.mp (hn.1.trans_eq he.symm)
  have hi : q n < c n+s := hm.lt_iff_lt.mp (he.trans_lt hn.2)
  rw [Real.dist_eq, sub_zero,abs_lt]
  constructor <;> linarith

end IsingGraphCovers.Ensemble.Peaks
