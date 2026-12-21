module
public import IsingGraphCovers.Paper01.BondExpansion

/-! Factor the restricted spin sum over the connected components of the open graph. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold.Bond
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : ℝ)

open Piece
def opened (A : Finset E) : Graph V A where
  src a := G.src a.val
  dst a := G.dst a.val
  loopless a := G.loopless a.val

variable (A : Finset E)

omit [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem onto (c : Idx (opened G A)) : ∃ v, tag (opened G A) v = c := by
  obtain ⟨v,hv⟩ := Classical.arbitrary (Vert (opened G A) c)
  exact ⟨v,hv⟩

def cell (c : Idx (opened G A)) : Finset V :=
  univ.filter (fun v => tag (opened G A) v = c)

def touched (D : Finset V) : Finset (Finset V) :=
  (D.image (tag (opened G A))).image (cell G A)

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem cell_inj : Function.Injective (cell G A) := by
  intro a b eq
  obtain ⟨v,hv⟩ := onto G A a
  have h : v ∈ cell G A a := mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  rw [eq] at h
  exact hv.symm.trans (mem_filter.mp h).2

omit [Fintype E] [DecidableEq E] in
theorem restrict (D : Finset V) :
    volume G h A (fun s => ∀ v ∈ D, s v = decide (0 ≤ h)) =
      ∏ c : Idx (opened G A), if c ∈ D.image (tag (opened G A)) then 1
        else 1 + exp (-2*(cell G A c).card * |h|) := by
  let H := opened G A
  let F := D.image (tag H)
  let W := fun (c : Idx H) (b : Bool) =>
    exp (h * sign b - |h|) ^ (cell G A c).card *
      (if c ∈ F → b = decide (0 ≤ h) then (1:ℝ) else 0)
  have loc (c : Idx H) : (∑ b : Bool, W c b) =
      if c ∈ F then 1 else 1 + exp (-2*(cell G A c).card * |h|) := by
    by_cases hh : 0 ≤ h
    · by_cases hf : c ∈ F <;>
        simp [W,hf,hh,abs_of_nonneg hh,sign,← exp_natCast_mul]
      ring_nf
    by_cases hf : c ∈ F <;>
      simp [W,hf,hh,abs_of_nonpos (le_of_not_ge hh),sign,← exp_natCast_mul]
    ring_nf
  let good := fun t : Spin (Idx H) => ∀ c ∈ F, t c = decide (0 ≤ h)
  calc
    _ = ∑ t : Spin (Idx H) with good t, field h (t ∘ tag H) := by
      let P := fun s : Spin V => ∀ v ∈ D, s v = decide (0 ≤ h)
      refine Eq.trans (b := ∑ s : Spin V with agree G A s ∧ P s, field h s) ?_ ?_
      · unfold volume
        congr!
      symm
      refine Finset.sum_bij (fun t _ => t ∘ tag H) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        refine mem_filter.mpr ⟨Finset.mem_univ _,fun e he => ?_,fun v hv =>
          (mem_filter.mp ht).2 _ (mem_image_of_mem _ hv)⟩
        exact congrArg t (dst H ⟨e,he⟩).symm
      · intro t _ u _ eq
        funext c
        obtain ⟨v,rfl⟩ := onto G A c
        exact congrFun eq v
      intro s hs
      obtain ⟨ag,fix⟩ := (mem_filter.mp hs).2
      choose v hv using onto G A
      let t : Spin (Idx H) := fun c => s (v c)
      have e : t ∘ tag H = s := by
        funext x
        exact along H s (fun d => ag d.val d.property)
          (SimpleGraph.ConnectedComponent.exact (hv (tag H x)))
      refine ⟨t,mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e⟩
      intro c hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      exact (congrFun e x).trans (fix x hx)
    _ = ∏ c : Idx H, ∑ b, W c b := by
      rw [Fintype.prod_sum W,sum_filter]
      refine sum_congr rfl fun t _ => ?_
      have e : field h (t ∘ tag H) =
          ∏ c, exp (h * sign (t c) - |h|) ^ (cell G A c).card := by
        rw [field,← Finset.prod_fiberwise _ (tag H)]
        refine prod_congr rfl fun c _ => ?_
        rw [← Finset.prod_const]
        refine prod_congr rfl fun v hv => ?_
        have hv' : tag H v = c := (mem_filter.mp hv).2
        simp only [Function.comp_apply,hv']
      simp only [W,Finset.prod_mul_distrib,Finset.prod_boole,Finset.mem_univ,true_implies,e,good]
      split <;> simp
    _ = _ := prod_congr rfl fun c _ => loc c

omit [Fintype E] [DecidableEq E] in
theorem conditional (D : Finset V) :
    volume G h A (fun s => ∀ v ∈ D, s v = decide (0 ≤ h)) =
      volume G h A (fun _ => True) * ∏ C ∈ touched G A D,
        (1 + exp (-2 * C.card * |h|))⁻¹ := by
  have free := restrict G h A ∅
  simp only [Finset.notMem_empty,false_implies,implies_true,Finset.image_empty,ite_false] at free
  rw [restrict,free,touched,prod_image (cell_inj G A).injOn]
  let f := fun c => 1 + exp (-2*(cell G A c).card * |h|)
  let S := D.image (tag (opened G A))
  have eq : (∏ c ∈ S, (f c)⁻¹) = ∏ c, if c ∈ S then (f c)⁻¹ else 1 := by
    rw [Finset.prod_ite_mem,Finset.univ_inter]
  rw [eq,← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  unfold f S
  split
  · exact (mul_inv_cancel₀ (by positivity)).symm
  rw [mul_one]

end IsingGraphCovers.Cold.Bond
