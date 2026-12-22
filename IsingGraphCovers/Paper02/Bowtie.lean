module
public import IsingGraphCovers.Paper02.Conditioning
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Part II, Theorem A(a). In a transitive pair, no sheet is fixed by
both permutations. The two disjoint fixed sets have fractions x and y.
This file optimizes the three-cell entropy, allowing empty cells. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Triangles
open Real Filter Set Ensemble Circuit
open scoped Topology Classical

namespace ConnectedEntropy

def b (x : ℝ) := -(x*log x) + (1-x)*log (1-x)
def table (x y : ℝ) := b x + b y - (1-x-y)*log (1-x-y) + (x+y)
def profile (s : ℝ) := 2*b (s/2) - (1-s)*log (1-s) + s

theorem continuous_b : Continuous b :=
  continuous_mul_log.neg.add (continuous_mul_log.comp (continuous_const.sub continuous_id'))

theorem b_deriv {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt b (-log (x*(1-x))-2) x := by
  have h1 := sub_pos.mpr h.2
  have d := (hasDerivAt_id' x).const_sub 1
  have u := (hasDerivAt_mul_log h.1.ne').neg.add ((hasDerivAt_mul_log h1.ne').comp x d)
  convert u using 1
  · rfl
  rw [log_mul h.1.ne' h1.ne']
  ring

theorem balance {x s : ℝ} (hx : 0 ≤ x) (hs : s ≤ 1) (h : x ≤ s/2) :
    b x + b (s-x) ≤ b (s/2) + b (s/2) := by
  have inc : MonotoneOn (fun z => b z + b (s-z)) (Icc 0 (s/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_b.add (continuous_b.comp (continuous_const.sub continuous_id'))).continuousOn
    · rw [interior_Icc]
      intro z hz
      have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,by linarith [hz.2]⟩
      have ht : s-z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1,hz.2],by linarith [hz.1]⟩
      exact ((b_deriv hz').add ((b_deriv ht).comp z ((hasDerivAt_id' z).const_sub s))).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,by linarith [hz.2]⟩
    have ht : s-z ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1,hz.2],by linarith [hz.1]⟩
    have d := (b_deriv hz').add ((b_deriv ht).comp z ((hasDerivAt_id' z).const_sub s))
    change 0 ≤ deriv (b + b ∘ (fun a : ℝ => s-a)) z
    rw [d.deriv]
    have hh := log_le_log (mul_pos hz.1 (sub_pos.mpr hz'.2))
      (show z*(1-z) ≤ (s-z)*(1-(s-z)) by
        linarith [mul_nonneg (show 0 ≤ s-2*z by linarith [hz.2]) (sub_nonneg.mpr hs)])
    linarith
  simpa only [show s-s/2 = s/2 by ring] using inc ⟨hx,h⟩ ⟨hx.trans h,le_rfl⟩ h

theorem reduce {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1) :
    table x y ≤ profile (x+y) := by
  unfold table profile
  rw [sub_sub]
  rcases le_total x y with h|h
  · have H := balance hx hs (by linarith)
    rw [add_sub_cancel_left] at H
    linarith
  have H := balance hy hs (by linarith)
  rw [add_sub_cancel_right] at H
  linarith

def odds (s : ℝ) := (1-s) / (s/2*(1-s/2))
def objective (c s : ℝ) := profile s + c*s
def saddle (c : ℝ) := (exp (-c) + √(exp (-c)^2+4))/2

theorem odds_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < odds s :=
  div_pos (sub_pos.mpr hs.2) (mul_pos (half_pos hs.1) (by linarith [hs.2]))

theorem odds_anti : StrictAntiOn odds (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  unfold odds
  rw [div_lt_div_iff₀ (mul_pos (half_pos hy.1) (by linarith [hy.2]))
    (mul_pos (half_pos hx.1) (by linarith [hx.2]))]
  linarith [mul_pos (sub_pos.mpr h) (show 0 < 2-x-y+x*y by linarith [hx.2,hy.2,mul_pos hx.1 hy.1])]

theorem deriv_objective (c : ℝ) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    deriv (objective c) s = log (odds s) + c := by
  have h : s/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hs.1,by linarith [hs.2]⟩
  have u := (hasDerivAt_id' s)
  have d := ((((b_deriv h).comp s (u.div_const 2)).const_mul 2).sub
    ((hasDerivAt_mul_log (sub_pos.mpr hs.2).ne').comp s (u.const_sub 1))).add u
  have a := (d.add (u.const_mul c)).deriv
  apply a.trans
  rw [odds,log_div (sub_pos.mpr hs.2).ne' (mul_pos h.1 (sub_pos.mpr h.2)).ne']
  ring

theorem saddle_eq (c : ℝ) : 1 < saddle c ∧ saddle c - 1/saddle c = exp (-c) := by
  have h := sq_sqrt (show 0 ≤ exp (-c)^2+4 by positivity)
  have u : 1 < saddle c := by
    unfold saddle
    have : 2 ≤ √(exp (-c)^2+4) := by nlinarith [sqrt_nonneg (exp (-c)^2+4)]
    linarith [exp_pos (-c)]
  refine ⟨u,?_⟩
  rw [sub_eq_iff_eq_add',eq_comm,← eq_sub_iff_add_eq,div_eq_iff (by linarith : saddle c ≠ 0)]
  unfold saddle
  linarith

theorem optimum (c : ℝ) :
    let s := 2/(1+saddle c)
    s ∈ Ioo (0:ℝ) 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, x ≠ s → objective c x < objective c s := by
  obtain ⟨u,eq⟩ := saddle_eq c
  let s := 2/(1+saddle c)
  have hp : 0 < saddle c := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨by unfold s; positivity,
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have ho : log (odds s) = -c := by
    have e : odds s = exp (-c) := by
      rw [← eq,odds,div_eq_iff (mul_pos (half_pos hs.1) (show 0 < 1-s/2 by linarith [hs.2])).ne']
      unfold s
      field_simp
      ring
    rw [e,log_exp]
  have cont : Continuous (objective c) := by
    exact (((continuous_const.mul (continuous_b.comp (continuous_id'.div_const 2))).sub
      (continuous_mul_log.comp (continuous_const.sub continuous_id'))).add
      continuous_id').add (continuous_const.mul continuous_id')
  refine ⟨hs,?_⟩
  intro x hx ne
  change x ≠ s at ne
  rcases lt_or_gt_of_ne ne with h|h
  · have inc : StrictMonoOn (objective c) (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
      rw [interior_Icc]
      intro z hz
      have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans hs.2⟩
      rw [deriv_objective c hz']
      linarith [log_lt_log (odds_pos hs) (odds_anti hz' hs hz.2)]
    exact inc ⟨hx.1,h.le⟩ ⟨hs.1.le,le_rfl⟩ h
  have dec : StrictAntiOn (objective c) (Icc s 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans hz.1,hz.2⟩
    rw [deriv_objective c hz']
    linarith [log_lt_log (odds_pos hz') (odds_anti hs hz' hz.1)]
  exact dec ⟨le_rfl,hs.2.le⟩ ⟨h.le,hx.2⟩ h

/-- The connected variational input before any entropy maximisation. -/
def TableFormula {X : ℕ → Type} [∀ n, Fintype (X n)]
    (B : ∀ n, Ensemble (n+1) (X n)) (q₀ : ℕ → ℝ) (p a : ℝ) : Prop :=
  ∃ C : ℕ → ℝ, ∀ f : ℝ → ℝ, Continuous f →
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
        table u v + f (p+a*(u+v)) ≤ table x y + f (p+a*(x+y))) ∧
      Tendsto (fun n => (log (∑ i, (B n).weight (q₀ n) i *
        exp (size n * f ((B n).pressure i))) - C n) / size n) atTop
        (𝓝 (table x y + f (p+a*(x+y))))

theorem TableFormula.contract {X : ℕ → Type} [∀ n, Fintype (X n)]
    {B : ∀ n, Ensemble (n+1) (X n)} {q₀ : ℕ → ℝ} {p a : ℝ}
    (H : TableFormula B q₀ p a) : Formula B q₀ p a profile := by
  obtain ⟨C,H⟩ := H
  refine ⟨C,?_⟩
  intro f hf
  obtain ⟨x,y,hx,hy,hs,hm,hl⟩ := H f hf
  have max (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      profile s + f (p+a*s) ≤ table x y + f (p+a*(x+y)) := by
    have k := hm (s/2) (s/2) (div_nonneg h.1 (by norm_num)) (div_nonneg h.1 (by norm_num)) (by linarith [h.2])
    rw [table,sub_sub,add_halves] at k
    unfold profile
    linarith
  have h : x+y ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hx hy,hs⟩
  have eq := le_antisymm (max _ h) (add_le_add_left (reduce hx hy hs) _)
  exact ⟨x+y,h,fun s hs => (max s hs).trans_eq eq.symm,eq.symm ▸ hl⟩

end ConnectedEntropy

open ConnectedEntropy

theorem bowtie_connected_window {J : ℝ}
    (H : TableFormula (fun n => bowtie.connectedCovers (fun _ => J) 0 (n+1))
      (Surfaces.reference 1 (cycleGain 3 J)) (P bowtie J) (cycleGain 3 J))
    (v : ℝ) {q : ℕ → ℝ} (hq : Tendsto (fun n => q n -
      (Surfaces.reference 1 (cycleGain 3 J) n + v)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    let A := cycleGain 3 J
    let C := fun n => bowtie.connectedCovers (fun _ => J) 0 (n+1)
    ∃ u > (1:ℝ), u - 1/u = exp (-(v*A)) ∧
      ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
        (C n).eventMass (q n) ((C n).region
          {z | ε ≤ |z-(P bowtie J + 2*A*(1-(u-1)/(u-1/u)))|}) ≤ exp (size n * (-δ)) := by
  intro A C
  let _inst : ∀ n, Nonempty (bowtie.ConnectedWiring (n+1)) :=
    Surfaces.connected_states bConn bRank.ge
  let u := saddle (v*A)
  obtain ⟨hu,eq⟩ := saddle_eq (v*A)
  obtain ⟨hs,hm⟩ := optimum (v*A)
  refine ⟨u,hu,eq,?_⟩
  have ident : 2*A*(1-(u-1)/(u-1/u)) = A*(2/(1+u)) := by
    have up : 0 < u := by unfold u; linarith
    have nz : u-1/u ≠ 0 := eq.trans_ne (exp_pos _).ne'
    have h1 : (u-1)/(u-1/u) = u/(1+u) := by
      rw [div_eq_div_iff nz (by positivity)]
      field_simp
      ring
    rw [h1]
    field_simp
    ring
  rw [ident]
  exact H.contract.single (bowtie.connected_bounded _ _) ⟨hs.1.le,hs.2.le⟩ hm hq he

theorem bowtie_all_window {J : ℝ}
    (H : Formula (fun n => bowtie.allCovers (fun _ => J) 0 (n+1))
      (Surfaces.reference 1 (cycleGain 3 J)) (P bowtie J) (2*cycleGain 3 J) (score 0 2 2 0))
    (v : ℝ) {q : ℕ → ℝ} (hq : Tendsto (fun n => q n -
      (Surfaces.reference 1 (cycleGain 3 J) n + v)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    let A := cycleGain 3 J
    let C := fun n => bowtie.allCovers (fun _ => J) 0 (n+1)
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      (C n).eventMass (q n) ((C n).region
        {z | ε ≤ |z-(P bowtie J + 2*A*min 1 (exp (v*A)))|}) ≤ exp (size n * (-δ)) :=
  H.independent_cycles (bowtie.covers_bounded _ _) zero_lt_two v hq he

/-- The connected response after the change of variable
1 − (u−1)/(u−1/u) = 1/(1+u). -/
def response (p a v : ℝ) := p + a*(2/(1+saddle (v*a)))

theorem response_strict {a : ℝ} (p : ℝ) (ha : 0 < a) : StrictMono (response p a) := by
  intro x y h
  have e := exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right h ha))
  have u : saddle (y*a) < saddle (x*a) := by
    have k := sqrt_le_sqrt (add_le_add_left
      (pow_le_pow_left₀ (exp_pos _).le e.le 2) 4)
    unfold saddle
    linarith
  have hp : 0 < 1+saddle (y*a) := by linarith [(saddle_eq (y*a)).1]
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_left zero_lt_two hp (by linarith : 1+saddle (y*a) < 1+saddle (x*a))) ha) _

theorem response_analytic (p a v : ℝ) : AnalyticAt ℝ (response p a) v := by
  have f : AnalyticAt ℝ (fun s : ℝ => saddle (s*a)) v := by
    have eq (s : ℝ) : √(exp (-(s*a))^2+4) = exp (log (exp (-(s*a))^2+4)/2) := by
      rw [← log_sqrt (by positivity),exp_log (by positivity)]
    simp only [saddle,eq]
    fun_prop (disch := positivity)
  unfold response
  have pos : 0 < 1+saddle (v*a) := by linarith [(saddle_eq (v*a)).1]
  exact analyticAt_const.add (analyticAt_const.mul
    (analyticAt_const.div (analyticAt_const.add f) pos.ne'))

end IsingGraphCovers.Triangles
