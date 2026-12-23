module

public import IsingGraphCovers.Paper07.Chart
public import IsingGraphCovers.Paper07.Signs

/-! The real BP solution set in a fixed Eulerian sector is the image of
the fixed points of `step`. Nonzero couplings are needed to exclude poles. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Finset Real
variable {V E : Type} (G : Graph V E) [Fintype E] [DecidableEq V] [DecidableEq E]
    {a : E → ℝ} {b : V → ℝ} {S : Finset E}

theorem cleared_iff {y : Dart E → ℝ} (hy : ∀ d, y d ≠ 0) :
    edgeSystem G a (totalField G b y) y ↔
      ∀ d, y d * (cavity G b y d + a d.1) = a d.1 * cavity G b y d + 1 := by
  apply forall_congr'
  intro d
  rw [field_factor G b y d]
  constructor
  · intro h
    apply mul_right_cancel₀ (hy (rev d))
    linear_combination h
  · intro h
    linear_combination y (rev d)*h

def reconstruct (b : V → ℝ) (S : Finset E) (x : Dart E → ℝ) :=
  decode G S (fieldLog G b S x) x

theorem reconstruct_root (ha : ∀ e, 0 < a e) (ha1 : ∀ e, a e ≠ 1)
    (hb : ∀ v, 0 < b v) (hs : Eulerian G S) {x : Dart E → ℝ}
    (hx : step G a b S x = x) : Admissible G a b (reconstruct G b S x) := by
  let u := fieldLog G b S x
  have hf : totalField G b (reconstruct G b S x) = fun v => exp (u v) :=
    (decode_field G hb hs u x).mpr rfl
  have hn : ∀ d, reconstruct G b S x d ≠ 0 := decode_ne G S u x
  have he := (positive_equations G ha u x).mpr (fun d => congrFun hx d)
  have he' : edgeSystem G a (totalField G b (reconstruct G b S x)) (reconstruct G b S x) := by
    rw [hf]
    exact flip_system G S (fun d => exp_ne_zero (x d)) he
  have hfix := (cleared_iff G hn).mp he'
  refine ⟨hn,?_,?_,hfix⟩
  · intro d hpole
    have h := hfix d
    rw [hpole,mul_zero] at h
    have heq : (a d.1 - 1)*(a d.1 + 1) = 0 := by
      linear_combination h + a d.1 * hpole
    exact (mul_ne_zero (sub_ne_zero.mpr (ha1 d.1)) (by have := ha d.1; positivity)) heq
  · intro v
    rw [hf]
    positivity

variable [Fintype V]

theorem represents (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v)
    (hs : Eulerian G S) (y : RealRoot G a b) (hS : sector G a b y = S) :
    ∃ x, step G a b S x = x ∧ reconstruct G b S x = y.val := by
  obtain ⟨hsign,hf⟩ := signedRoots G ha hb y
  let F := totalField G b y.val
  let u (v : V) := log (F v)
  let p := flip G S F y.val
  let x (d : Dart E) := log (p d)
  have hn (d : Dart E) : y.val d < 0 ↔ d.1 ∈ S := by
    rw [← hS]
    rcases d with ⟨e,s⟩
    cases s <;> simp [sector,negEdges,hsign e]
  have hpos (d : Dart E) : 0 < p d := by
    unfold p flip
    split
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos (hf _)) ((hn d).mpr ‹_›)
    · exact lt_of_le_of_ne (not_lt.mp (mt (hn d).mp ‹_›)) (y.property.nonzero d).symm
  have hF : (fun v => exp (u v)) = F := funext fun v => exp_log (hf v)
  have hP : (fun d => exp (x d)) = p := funext fun d => exp_log (hpos d)
  have hdec : decode G S u x = y.val := by
    rw [decode,hF,hP]
    exact flip_twice G S hf y.val
  have hu : fieldLog G b S x = u := by
    apply (decode_field G hb hs u x).mp
    rw [hdec,hF]
  refine ⟨x,?_,by rw [reconstruct,hu,hdec]⟩
  change (fun d => update (a d.1) (fieldLog G b S x (tail G d) - x (rev d))) = x
  rw [hu,funext_iff,← positive_equations G ha u x,hF,hP]
  exact flip_system G S y.property.nonzero
    ((cleared_iff G y.property.nonzero).mpr y.property.fixed)

theorem one_per_sector (ha : ∀ e, 0 < a e) (ha1 : ∀ e, a e ≠ 1)
    (hb : ∀ v, 0 < b v)
    (h : ∀ S, Eulerian G S → ∃! x, step G a b S x = x) : OnePerSector G a b := by
  intro S hs
  obtain ⟨x,hx,hu⟩ := h S hs
  refine ⟨⟨_,reconstruct_root G ha ha1 hb hs hx⟩,decode_sector G S _ x,?_⟩
  intro y hy
  obtain ⟨x',hx',hr⟩ := represents G ha hb hs y hy
  rw [hu x' hx'] at hr
  exact Subtype.ext hr.symm

end IsingGraphCovers.PaperVII
