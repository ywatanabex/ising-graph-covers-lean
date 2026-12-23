module
public import IsingGraphCovers.Paper04.Thin

/-! The all-tetrahedral event and an interior pressure cut have the same
limiting profile. Their exact finite medians differ by o(1/M). -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology
variable {J x θ : ℝ} {p q : ℕ → ℝ}

def profile (J x s : ℝ) :=
  exp (s*(gain J*(1-x))) / (1+exp (s*(gain J*(1-x))))

theorem jump_size (H : Law J) (jump : Jump J x) : 0 < gain J*(1-x) :=
  mul_pos H.count.ha (by linarith [jump.small.2])

private theorem cutoff (H : Endpoint J) (jump : Jump J x) {δ : ℝ} (hd : 0 < δ) :
    ∃ τ ∈ Ioo (P J+gain J*x) (P J+gain J), ∀ n q,
      let A := covers J n
      let R := A.region (Ioi τ)
      mass J n q ≤ A.eventMass q R ∧
      A.eventMass q R ≤ mass J n q + A.eventMass q (thin δ n) := by
  have ha := H.count.ha
  obtain ⟨z,l,r⟩ := exists_between (show max x (1-3/8*δ) < (1:ℝ) from
    max_lt (by linarith [jump.small.2]) (by linarith))
  have l₁ := (le_max_left ..).trans_lt l
  have l₂ := (le_max_right ..).trans_lt l
  refine ⟨P J+gain J*z,⟨by nlinarith,by nlinarith⟩,?_⟩
  intro n q A R
  have hR (w) : w ∈ R ↔ z < X J n w := by
    rw [show R = (covers J n).region (Ioi (P J+gain J*z)) from rfl,
      mem_region,mem_Ioi,H.count.pressure,add_lt_add_iff_left,mul_lt_mul_iff_right₀ ha]
  constructor
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => (A.prob_pos q w).le)
    intro w hw
    exact (hR w).mpr (r.trans_eq ((H.top w).mp hw).symm)
  change ∑ w ∈ R, A.prob q w ≤ ∑ w ∈ complete n, A.prob q w + ∑ w ∈ thin δ n, A.prob q w
  rw [← Finset.sum_union_inter]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun w _ _ => (A.prob_pos q w).le)) (Finset.sum_nonneg fun w _ => (A.prob_pos q w).le)
  intro w hw
  rw [Finset.mem_union]
  apply or_iff_not_imp_left.mpr
  intro no
  have pos : 0 < missing n w := Nat.pos_of_ne_zero
    (fun e => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,?_⟩
  have e : 1-X J n w < 3/8*δ := by linarith [(hR w).mp hw]
  linarith [(H.deficit w).1,mul_lt_mul_of_pos_right e (size_pos n)]

theorem Endpoint.profile_at_cut (H : Endpoint J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hp : Peaks.Half (covers J) θ p)
    (s : ℝ) : Tendsto (fun n => mass J n (p n+s/size n)) atTop (𝓝 (profile J x s)) := by
  let y := log (x*(1-x)^2)/gain J
  let B := |(y-1)*gain J|
  have ha := H.count.ha
  have hq : ∀ᶠ n in atTop, 3*log (size n)-B ≤ (p n+s/size n)*gain J := by
    have lim := (jump.peaks.location ht hp).add ((tendsto_const_nhds (x := s)).div_atTop size_atTop)
    filter_upwards [lim.eventually_const_lt (show (-1:ℝ) < 0+0 by norm_num)] with n hn
    change -1 < p n - (3/gain J*log (size n) + y) + s/size n at hn
    have e : 3/gain J*log (size n)*gain J = 3*log (size n) := by field_simp
    unfold B
    linarith [neg_le_abs ((y-1)*gain J),mul_lt_mul_of_pos_right hn ha]
  obtain ⟨δ,hd,thinLim⟩ := H.thin_limit (show 0 ≤ B from abs_nonneg _)
  obtain ⟨τ,hu,sandwich⟩ := cutoff H jump hd
  have a := jump.peaks.logistic ht hp hu s
  rw [show P J+gain J-(P J+gain J*x) = gain J*(1-x) by ring] at a
  have b := a.sub (thinLim (fun n => p n+s/size n) hq)
  rw [sub_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le b a
    (fun n => sub_le_iff_le_add.mpr (sandwich n _).2) (fun n => (sandwich n _).1)

theorem Endpoint.equivalent (H : Endpoint J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hp : Peaks.Half (covers J) θ p)
    (hq : Exact J q) :
    Tendsto (fun n => size n * (q n - p n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun s hs => ?_
  have d := jump_size H.toLaw jump
  have left : profile J x (-s) < 1/2 := by
    rw [profile,div_lt_iff₀ (by positivity)]
    linarith [exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) d)]
  have right : 1/2 < profile J x s := by
    rw [profile,lt_div_iff₀ (by positivity)]
    linarith [one_lt_exp_iff.mpr (mul_pos hs d)]
  filter_upwards [eventually_ge_atTop 1,(H.profile_at_cut jump ht hp (-s)).eventually_lt_const left,
    (H.profile_at_cut jump ht hp s).eventually_const_lt right] with n hn hl hr
  have L : p n + -s / size n < q n :=
    (H.strict hn).lt_iff_lt.mp (hl.trans_eq (hq n hn).symm)
  have R : q n < p n + s / size n :=
    (H.strict hn).lt_iff_lt.mp ((hq n hn).trans_lt hr)
  rw [Real.dist_eq,sub_zero,abs_lt,mul_comm]
  constructor
  · exact (div_lt_iff₀ (size_pos n)).mp (by linarith)
  · exact (lt_div_iff₀ (size_pos n)).mp (by linarith)

theorem Endpoint.location (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) :
    Tendsto (fun n => q n - reference J x n) atTop (𝓝 0) := by
  obtain ⟨θ,l,r⟩ := exists_between jump.peaks.lt
  have ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J) := ⟨l,r⟩
  obtain ⟨p,hp⟩ := jump.peaks.centers ht
  have lim := ((H.equivalent jump ht hp hq).div_atTop size_atTop).add
    (jump.peaks.location ht hp)
  rw [zero_add] at lim
  refine lim.congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (size_pos n).ne']
  ring

end IsingGraphCovers.Tetrahedron
