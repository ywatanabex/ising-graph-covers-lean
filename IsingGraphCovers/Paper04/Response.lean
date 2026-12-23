module
public import IsingGraphCovers.Paper04.Tetrahedron
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv

/-! The connected variational problem on the closed density interval.
Here c is the diamond weight times the order offset. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Filter Set
open scoped Topology

def score (c x : ℝ) := (2+c)*x - 4*((1-x)*log (1-x)) +
    (6-5*x)*log (1-5*x/6) - x*log (x/6)

private theorem score_eq (c : ℝ) :
    score c = fun x => (2+c)*x - 4*((1-x)*log (1-x)) +
      6*((1-5*x/6)*log (1-5*x/6)) - 6*((x/6)*log (x/6)) := by
  funext x
  unfold score
  ring

theorem score_continuous (c : ℝ) : Continuous (score c) := by
  rw [score_eq]
  have a := continuous_mul_log.comp (show Continuous (fun x : ℝ => 1-x) by fun_prop)
  have b := continuous_mul_log.comp (show Continuous (fun x : ℝ => 1-5*x/6) by fun_prop)
  have d := continuous_mul_log.comp (show Continuous (fun x : ℝ => x/6) by fun_prop)
  exact (((continuous_const.mul continuous_id).sub (continuous_const.mul a)).add
    (continuous_const.mul b)).sub (continuous_const.mul d)

theorem score_deriv (c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (score c) (gconDeriv c x) x := by
  have h1 : 1-x ≠ 0 := by linarith [hx.2]
  have h5 : 1-5*x/6 ≠ 0 := by linarith [hx.2]
  have h6 : x/6 ≠ 0 := by linarith [hx.1]
  have id' := hasDerivAt_id' x
  have a := (hasDerivAt_mul_log h1).comp x (id'.const_sub 1)
  have b := (hasDerivAt_mul_log h5).comp x (((id'.const_mul 5).div_const 6).const_sub 1)
  have d := (hasDerivAt_mul_log h6).comp x (id'.div_const 6)
  rw [score_eq]
  convert (((id'.const_mul (2+c)).sub (a.const_mul 4)).add (b.const_mul 6)).sub
    (d.const_mul 6) using 1
  · rfl
  · unfold gconDeriv
    rw [log_div hx.1.ne' (by norm_num : (6:ℝ) ≠ 0)]
    ring

theorem concave (c : ℝ) : StrictConcaveOn ℝ (Icc (0:ℝ) 1) (score c) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc ..) (score_continuous c).continuousOn
  rw [interior_Icc]
  intro x hx
  have eq : deriv (score c) =ᶠ[𝓝 x] gconDeriv c :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ h => (score_deriv c h).deriv
  change deriv (deriv (score c)) x < 0
  rw [eq.deriv_eq,(hasDerivAt_gconDeriv c hx).deriv]
  exact gconDeriv_deriv_neg hx

def root (c : ℝ) := (existsUnique_stationary c).exists.choose
def response (c : ℝ) := xOfP (root c)

theorem root_mem (c : ℝ) : root c ∈ Ioo (0:ℝ) 1 :=
  (existsUnique_stationary c).exists.choose_spec.1

theorem phi_root (c : ℝ) : phi (root c) = c :=
  (phi_eq_iff _ (root_mem c)).mpr (existsUnique_stationary c).exists.choose_spec.2

theorem root_phi {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : root (phi p) = p :=
  phi_strictMonoOn.injOn (root_mem _) hp (phi_root _)

theorem root_mono : StrictMono root := by
  intro x y h
  exact (phi_strictMonoOn.lt_iff_lt (root_mem x) (root_mem y)).mp (by rwa [phi_root,phi_root])

theorem root_analytic (c : ℝ) : AnalyticAt ℝ root c := by
  let p := root c
  have hp : p ∈ Ioo (0:ℝ) 1 := root_mem _
  have an : AnalyticAt ℝ phi p := by
    unfold phi
    fun_prop (disch := linarith [hp.1,hp.2])
  have nz : deriv phi p ≠ 0 := by
    rw [(hasDerivAt_phi hp).deriv]
    exact (phi_deriv_pos hp).ne'
  suffices a : AnalyticAt ℝ root (phi p) by simpa [p,phi_root] using a
  apply (analyticAt_comp_iff_of_deriv_ne_zero an nz).mp
  apply (analyticAt_id (𝕜 := ℝ) (z := p)).congr
  filter_upwards [isOpen_Ioo.mem_nhds hp] with y hy
  exact (root_phi hy).symm

theorem response_mem (c : ℝ) : response c ∈ Ioo (0:ℝ) 1 := xOfP_mem (root_mem c)

theorem response_analytic (c : ℝ) : AnalyticAt ℝ response c := by
  have a := root_analytic c
  unfold response xOfP
  fun_prop (disch := linarith [(root_mem c).1])

theorem response_mono : StrictMono response := fun a b hab =>
  xOfP_strictMonoOn (root_mem a) (root_mem b) (root_mono hab)

theorem response_range : range response = Ioo (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨c,rfl⟩
    exact response_mem c
  intro hx
  exact ⟨phi (pOfX x),by rw [response,root_phi (pOfX_mem hx),xOfP_pOfX hx.2]⟩

theorem stationary (c : ℝ) : HasDerivAt (score c) 0 (response c) := by
  have h := score_deriv c (response_mem c)
  rwa [gconDeriv_eq _ (response_mem c), (stationary_iff c (response_mem c)).mpr
    (by rw [response,pOfX_xOfP (root_mem c).1.le]; exact (existsUnique_stationary c).exists.choose_spec.2)] at h

/-- Strict inequality includes both endpoints. -/
theorem unique_maximum (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ne : x ≠ response c) :
    score c x < score c (response c) := by
  have hy := Ioo_subset_Icc_self (response_mem c)
  rcases ne.lt_or_gt with h|h
  · have a := (concave c).lt_slope_of_hasDerivAt hx hy h (stationary c)
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr h)] at a
    linarith
  have a := (concave c).slope_lt_of_hasDerivAt hy hx h (stationary c)
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr h)] at a
  linarith

end IsingGraphCovers.Tetrahedron
