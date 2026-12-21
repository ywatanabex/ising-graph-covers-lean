module
public import IsingGraphCovers.Paper01.LowBranch

/-! Part I, Theorem A(e). Every zero of height O(1/M) lies within
O(1/M) in real part of the half-probability center. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {B : ∀ n, Ensemble (n+1) (X n)} {q c : ℕ → ℝ} {l h θ : ℝ}

/-- Outside a fixed rescaled interval, the mass above any prescribed
intermediate cut is small on the left, and the mass below a possibly
different cut is small on the right. -/
theorem Peaks.cut_tails (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Peaks.Half B θ q)
    {u v ε : ℝ} (hu : u ∈ Ioo l h) (hv : v ∈ Ioo l h) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ p : ℝ,
      (p ≤ q n-C/size n → (B n).eventMass p ((B n).region (Ioi u)) < ε) ∧
      (q n+C/size n ≤ p → (B n).eventMass p ((B n).region (Iic v)) < ε) := by
  classical
  let b := min 1 ε / 2
  have hb : 0 < b := half_pos (lt_min one_pos he)
  have hb1 : b < 1 := by unfold b; linarith [min_le_left (1:ℝ) ε]
  have hbe : b < ε := by unfold b; linarith [min_le_right (1:ℝ) ε]
  let C := -log b/(h-l)
  have hg := sub_pos.mpr H.lt
  have hC : 0 < C := div_pos (neg_pos.mpr (log_neg hb hb1)) hg
  have eq : C*(h-l) = -log b := div_mul_cancel₀ _ hg.ne'
  have low : exp (-C*(h-l))/(1+exp (-C*(h-l))) < ε := by
    rw [neg_mul,eq,neg_neg,exp_log hb,div_lt_iff₀ (by positivity)]
    nlinarith
  have high : 1-ε < exp (C*(h-l))/(1+exp (C*(h-l))) := by
    rw [eq,exp_neg,exp_log hb,lt_div_iff₀ (by positivity)]
    field_simp
    nlinarith
  refine ⟨C,hC,?_⟩
  filter_upwards [(H.logistic ht hq hu (-C)).eventually_lt_const low,
    (H.logistic ht hq hv C).eventually (lt_mem_nhds high)] with n hn hn' p
  constructor
  · intro hp
    change (B n).eventMass (q n + -C/size n) _ < ε at hn
    rw [neg_div, ← sub_eq_add_neg] at hn
    exact ((B n).cut_mono u hp).trans_lt hn
  · intro hp
    have hi : 1-ε < (B n).eventMass p ((B n).region (Ioi v)) :=
      lt_of_lt_of_le hn' ((B n).cut_mono v hp)
    have co := (B n).eventMass_add_compl ((B n).region (Ioi v)) p
    rw [compl_upper] at co
    linarith

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
private theorem mass_union {M : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (A : Ensemble M Ω) (q : ℝ) (S T : Finset Ω) :
    A.eventMass q (S ∪ T) ≤ A.eventMass q S + A.eventMass q T := by
  unfold eventMass
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (A.eventMass_nonneg q (S ∩ T))

variable {r a pB x : ℝ} {u : ∀ n, X n → ℝ}

/-- A real-axis localization result. In particular a compact plot of the
rescaled replica zeros cannot miss a second sequence at the same height
but diverging rescaled real part. -/
theorem Count.localization (H : Count B r a pB u) (hr : 1 < r)
    (hx : x ∈ Ioo 0 (1/r)) (root : log x = r * (x-1))
    (ht : θ ∈ Ioo x 1)
    (hq : ∀ᶠ n in atTop, (B n).eventMass (q n) (cut u θ n) = 1/2)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ z : ℂ, (B n).replica z = 0 →
        size n * |z.im| ≤ A → size n * |z.re - q n| ≤ C := by
  classical
  have ha := H.ha
  have hp := H.peaks hr hx root
  have inside (t : ℝ) (h : t ∈ Ioo x 1) : pB+a*t ∈ Ioo (pB+a*x) (pB+a) :=
    ⟨by linarith [mul_lt_mul_of_pos_left h.1 ha],by linarith [mul_lt_of_lt_one_right ha h.2]⟩
  simp_rw [H.cut_eq] at hq
  obtain ⟨t,hxt,ht'⟩ := exists_between hx.2
  have ht1 := ht'.trans ((div_lt_one (by linarith : 0 < r)).mpr hr)
  let d := min ((1-x)/2) (π/(4*A*a))
  have hd : 0 < d := lt_min (half_pos (sub_pos.mpr (ht.1.trans ht.2)))
    (div_pos pi_pos (by positivity))
  have ht2 : 1-d ∈ Ioo x 1 := by
    have h := min_le_left ((1-x)/2) (π/(4*A*a))
    constructor <;> unfold d at * <;> linarith [ht.1,ht.2]
  let R := a*d
  have hR : A*R < π/2 := by
    have aux := (le_div_iff₀ (show 0 < 4*A*a by positivity)).mp
      (show d ≤ π/(4*A*a) from min_le_right ..)
    unfold R
    linarith [pi_pos]
  have hcos : 0 < cos (A*R) := cos_pos_of_mem_Ioo
    ⟨by unfold R; linarith [mul_pos hA (mul_pos ha hd),pi_pos], hR⟩
  have he := half_pos (half_pos hcos)
  obtain ⟨C,hC,hc⟩ := hp.cut_tails (inside θ ht) hq (inside t ⟨hxt,ht1⟩) (inside _ ht2) he
  obtain ⟨η,hη,lo⟩ := H.low_branch hr ht' hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,lo,(exp_decay hη).eventually_lt_const he] with n hn hlow htail z hz hb
  have hb' : |size n * z.im| ≤ A := by
    rw [abs_mul, abs_of_pos (size_pos n)]
    exact hb
  by_contra! outside
  have dist : C/size n < |z.re-q n| := (div_lt_iff₀' (size_pos n)).mpr outside
  rcases lt_or_gt_of_ne (show z.re ≠ q n by
    intro e; rw [e,sub_self,abs_zero] at dist; exact (div_pos hC (size_pos n)).not_gt dist)
    with hl|hh
  · rw [abs_of_neg (sub_neg.mpr hl)] at dist
    have upper := (hn z.re).1 (by linarith)
    obtain ⟨y,hy⟩ := hlow z.re
    let S := (B n).region (Ioi (pB+a*t))
    let T := Finset.univ.filter (fun i => u n i ≤ t ∧ d ≤ |u n i-y|)
    apply (B n).arc_exclusion hb' hR (p := pB+a*y) (S ∪ T) ?_ ?_ hz
    · intro i hi
      have left : u n i ≤ t := le_of_not_gt fun hi' => hi (Finset.mem_union_left _ (by
        apply (B n).mem_region.mpr
        rw [H.pressure,mem_Ioi]
        linarith [mul_lt_mul_of_pos_left hi' ha]))
      have close : |u n i-y| < d := not_le.mp fun h => hi (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,left,h⟩))
      rw [H.pressure,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left close.le ha.le
    · apply lt_of_le_of_lt (mass_union ..)
      change (B n).eventMass z.re S < _ at upper
      change (B n).eventMass z.re T ≤ _ at hy
      linarith
  · rw [abs_of_pos (sub_pos.mpr hh)] at dist
    have lower := (hn z.re).2 (by linarith)
    refine (B n).arc_exclusion hb' hR (p := pB+a) _ ?_ (lt_trans lower
      (by linarith)) hz
    intro i hi
    have side : pB+a*(1-d) < (B n).pressure i :=
      not_le.mp fun h => hi ((B n).mem_region.mpr h)
    rw [H.pressure] at side ⊢
    unfold R
    rw [abs_le]
    constructor <;> linarith [mul_le_of_le_one_right ha.le (H.unit n i).2,mul_pos ha hd]

end IsingGraphCovers.Ensemble
