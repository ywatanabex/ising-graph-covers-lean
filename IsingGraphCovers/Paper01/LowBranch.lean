module
public import IsingGraphCovers.Paper01.Height
public import Mathlib.Analysis.Convex.Deriv

/-! Uniform concentration on the low-pressure branch. Strict midpoint
concavity and the count at q = 0 suffice, even for unbounded tilts. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble.Count
open Filter Set Metric Real
open scoped Topology
variable {r a pB t d : ℝ}

theorem continuous_rate (r k : ℝ) : Continuous (Rate.rate r k) := by
  have hf : Continuous (fun y : ℝ => 1 - y) := continuous_const.sub continuous_id
  exact (((continuous_const.mul continuous_id).sub continuous_mul_log).add
    (continuous_const.mul (continuous_mul_log.comp hf))).add (continuous_const.mul continuous_id)

theorem low_concave (hr : 1 < r) (ht : t < 1/r) :
    StrictConcaveOn ℝ (Icc 0 t) (Rate.rate r 0) := by
  have hr' : 0 < r := by linarith
  have ht' := ht.trans ((div_lt_one hr').mpr hr)
  have hi {x : ℝ} (hx : x ∈ Ioo 0 t) : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ht'⟩
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc ..) (continuous_rate ..).continuousOn
  rw [interior_Icc]
  let g := fun x : ℝ => 0 - log x - (r - 1) * log (1 - x)
  have anti : StrictAntiOn g (Ioo 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
    · exact fun x hx => (Rate.hasDerivAt_rate_deriv (r := r) (c := 0) (hi hx)).continuousAt.continuousWithinAt
    rw [interior_Ioo]
    intro x hx
    unfold g
    rw [(Rate.hasDerivAt_rate_deriv (hi hx)).deriv]
    apply div_neg_of_neg_of_pos _ (mul_pos hx.1 (sub_pos.mpr (hi hx).2))
    linarith [(lt_div_iff₀ hr').mp (hx.2.trans ht)]
  exact anti.congr fun x hx => (Rate.hasDerivAt_rate (hi hx)).deriv.symm

/-- The midpoint deficit is uniformly positive for separated pairs. -/
theorem low_gap (hr : 1 < r) (ht : t < 1/r) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, d ≤ |x-y| →
      Rate.rate r 0 x + Rate.rate r 0 y + δ ≤ 2 * Rate.rate r 0 ((x+y)/2) := by
  let K := (Icc 0 t ×ˢ Icc 0 t) ∩ {z : ℝ × ℝ | d ≤ |z.1-z.2|}
  have cp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℝ × ℝ => |z.1-z.2|))
  let f := Rate.rate r 0
  let g := fun z : ℝ × ℝ => 2*f ((z.1+z.2)/2) - (f z.1 + f z.2)
  have hc : Continuous f := continuous_rate ..
  have hg : Continuous g := by unfold g; fun_prop
  have pos (z : ℝ × ℝ) (hz : z ∈ K) : 0 < g z := by
    have ne : z.1 ≠ z.2 := by
      have h : d ≤ |z.1-z.2| := hz.2
      intro he
      rw [he,sub_self,abs_zero] at h
      exact hd.not_ge h
    have h := (low_concave hr ht).2 hz.1.1 hz.1.2 ne
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show 1/2*z.1+1/2*z.2 = (z.1+z.2)/2 by ring] at h
    unfold g f
    linarith
  rcases K.eq_empty_or_nonempty with he | hn
  · refine ⟨1,one_pos,fun x hx y hy hxy => ?_⟩
    exact (he.subset (show (x,y) ∈ K from ⟨⟨hx,hy⟩,hxy⟩)).elim
  obtain ⟨z,hz,hmin⟩ := cp.exists_isMinOn hn hg.continuousOn
  refine ⟨g z,pos z hz,fun x hx y hy hxy => ?_⟩
  have h : g z ≤ g (x,y) := hmin (show (x,y) ∈ K from ⟨⟨hx,hy⟩,hxy⟩)
  dsimp [g,f] at h ⊢
  linarith

/- Compare one window to a third one. The shift e is chosen so the terms
proportional to q cancel upon adding the bounds for x and y. -/
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
    {B : ∀ n, Ensemble (n+1) (X n)} {u : ∀ n, X n → ℝ}

theorem shifted (H : Count B r a pB u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q e : ℝ, (0 ≤ q ∧ e = 2*width n) ∨ (q ≤ 0 ∧ e = -2*width n) →
    ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
      (B n).eventMass q (band u n x) ≤ exp (size n *
      (q*a*(x-z+e) + baseScore r n x - baseScore r n z + 2*ε)) := by
  filter_upwards [H.localCount _ he] with n hn q e hq x hx z hz
  refine (B n).upper_exp (hn x hx).2 (hn z hz).1 (D := q*a*(x-z+e)) ?_ (by linarith)
  intro i hi j hj
  have h1 : |u n i-x| ≤ width n := (Finset.mem_filter.mp hi).2
  have h2 : |u n j-z| ≤ width n := (Finset.mem_filter.mp hj).2
  rw [H.pressure,H.pressure,sub_zero,add_sub_add_left_eq_sub,← mul_sub,← mul_assoc]
  rcases hq with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp H.ha.le)
    linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]
  · apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg hp H.ha.le)
    linarith [(abs_le.mp h1).1,(abs_le.mp h2).2]


theorem pair_suppression (H : Count B r a pB u) (hr : 1 < r)
    (ht : t < 1/r) (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ q : ℝ,
      ∀ x ∈ Icc 0 t, ∀ y ∈ Icc 0 t, d ≤ |x-y| →
      (B n).eventMass q (band u n x) * (B n).eventMass q (band u n y) ≤
        exp (size n * (-η)) := by
  obtain ⟨δ,hδ,hg⟩ := low_gap hr ht hd
  have tv := ht.trans ((div_lt_one (by linarith : 0 < r)).mpr hr)
  have hp : 0 < δ/20 := by positivity
  obtain ⟨b,hb,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 1) (continuous_rate r 0).continuousOn) _ hp
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [H.shifted hp,width_vanish.eventually_lt_const (show 0 < d/4 by positivity),
      width_vanish.eventually_lt_const (half_pos hb),(tilt_error r 0).eventually_lt_const hp]
    with n hn hw hw' he q x hx y hy hxy
  let e := if 0 ≤ q then 2*width n else -2*width n
  have choice : 0 ≤ q ∧ e = 2*width n ∨ q ≤ 0 ∧ e = -2*width n := by
    unfold e
    split
    · exact .inl ⟨by assumption,rfl⟩
    · exact .inr ⟨le_of_not_ge (by assumption),rfl⟩
  have ae : |e| = 2*width n := by
    have hp : 0 ≤ width n := sq_nonneg _
    rcases choice with ⟨_,h⟩ | ⟨_,h⟩
    · rw [h,abs_of_nonneg (by positivity)]
    · rw [h,neg_mul,abs_neg,abs_of_nonneg (by positivity)]
  let m := (x+y)/2
  let z := m+e
  have bounds : d/2 ≤ m ∧ m ≤ 1-d/2 := by
    unfold m
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hxy
      constructor <;> linarith [hx.1,hy.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hxy
      constructor <;> linarith [hx.2,hy.1]
  have hm : m ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [bounds.1,bounds.2]
  have hz : z ∈ Icc (0:ℝ) 1 := by
    unfold z
    constructor <;> linarith [bounds.1,bounds.2,le_abs_self e,neg_le_abs e]
  have near : dist m z < b := by
    rw [Real.dist_eq,abs_sub_comm,show z-m = e by unfold z; ring,ae]
    linarith
  have cost := (abs_lt.mp (show |Rate.rate r 0 m - Rate.rate r 0 z| < δ/20 by
    rw [← Real.dist_eq]; exact hu m hm z hz near)).2
  have bnd : r * log (size n) * e ≤ 2*(δ/20) := by
    apply (le_abs_self _).trans
    rw [abs_mul,ae]
    rw [add_zero] at he
    linarith
  have up (v : ℝ) (hv : v ∈ Icc 0 t) := hn q e choice v ⟨hv.1,hv.2.trans tv.le⟩ z hz
  apply (mul_le_mul (up x hx) (up y hy) ((B n).eventMass_nonneg ..) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (size_pos n).le
  have id : x-z+e + (y-z+e) = 0 := by unfold z m; ring
  have gz : 2*z-x-y = 2*e := by unfold z m; ring
  have gap : Rate.rate r 0 x + Rate.rate r 0 y + δ ≤ 2*Rate.rate r 0 m := hg x hx y hy hxy
  unfold baseScore
  linarith [congrArg (fun v => q*a*v) id,congrArg (fun v => r*log (size n)*v) gz]


/-- Uniformly for all q, the part of the law below t is concentrated near
one point, up to exponentially small *absolute* error. -/
theorem low_branch (H : Count B r a pB u) (hr : 1 < r)
    (ht : t < 1/r) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ q : ℝ,
      ∃ x : ℝ, (B n).eventMass q (Finset.univ.filter
        (fun i => u n i ≤ t ∧ d ≤ |u n i - x|)) ≤ exp (size n * (-ε)) := by
  obtain ⟨η,hη,h⟩ := H.pair_suppression hr ht hd
  have hp := show 0 < η/4 by positivity
  refine ⟨η/4,hp,?_⟩
  filter_upwards [h,mesh_fits,grid_cost hp] with n hn hw hc q
  let S := Finset.univ.filter fun i => u n i ≤ t
  let mass := fun i => (B n).eventMass q (band u n (u n i))
  by_cases hem : S.Nonempty
  · obtain ⟨j,hj,hm⟩ := S.exists_max_image mass hem
    refine ⟨u n j, ?_⟩
    apply (grid_bound (B n) q (u n) (H.unit n) _ hw (exp_pos (size n * (-(η/2)))).le ?_).trans
    · apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
      rw [← exp_add]
      apply exp_le_exp.mpr
      exact le_of_eq (by ring)
    intro i hi
    obtain ⟨hit,hij⟩ := (Finset.mem_filter.mp hi).2
    have le := hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)
    have prod : mass i * mass j ≤ exp (size n * (-η)) :=
      hn q _ ⟨(H.unit n i).1,hit⟩ _ ⟨(H.unit n j).1,(Finset.mem_filter.mp hj).2⟩ hij
    have hi' : 0 ≤ mass i := (B n).eventMass_nonneg ..
    apply (sq_le_sq₀ hi' (exp_pos _).le).mp
    rw [sq,sq,← exp_add,show size n * (-(η/2)) + size n * (-(η/2)) = size n * (-η) by ring]
    exact (mul_le_mul_of_nonneg_left le hi').trans prod
  · refine ⟨0,?_⟩
    have none : (Finset.univ.filter fun i => u n i ≤ t ∧ d ≤ |u n i - 0|) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨i,hi⟩
      exact hem ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩⟩
    rw [none,eventMass,Finset.sum_empty]
    exact (exp_pos _).le

end IsingGraphCovers.Ensemble.Count
