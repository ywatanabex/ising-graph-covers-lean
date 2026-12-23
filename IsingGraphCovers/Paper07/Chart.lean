module

public import IsingGraphCovers.Paper07.Core

/-! Paper VII, Proposition 3.2. Instead of solving a quadratic for each
edge, switch branches by an involution with the vertex fields held fixed.
Use the log of the positive representative as the contraction variable. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Finset Real
variable {V E : Type} (G : Graph V E) [DecidableEq E]

def flip (S : Finset E) (F : V → ℝ) (y : Dart E → ℝ) (d : Dart E) :=
  if d.1 ∈ S then -F (head G d) / y d else y d

def edgeSystem (a : E → ℝ) (F : V → ℝ) (y : Dart E → ℝ) : Prop :=
  ∀ d, y d * (F (tail G d) + a d.1 * y (rev d)) =
    a d.1 * F (tail G d) + y (rev d)

theorem flip_twice (S : Finset E) {F : V → ℝ} (hf : ∀ v, 0 < F v) (y : Dart E → ℝ) :
    flip G S F (flip G S F y) = y := by
  funext d
  by_cases h : d.1 ∈ S
  · simp [flip,h,(hf (head G d)).ne']
  · simp [flip,h]

theorem flip_system (S : Finset E) {a : E → ℝ} {F : V → ℝ} {y : Dart E → ℝ}
    (hn : ∀ d, y d ≠ 0) (he : edgeSystem G a F y) :
    edgeSystem G a F (flip G S F y) := by
  intro d
  by_cases h : d.1 ∈ S
  · have hr := he (rev d)
    rw [rev_rev,tail_rev,rev_edge] at hr
    simp only [flip,rev_edge,h,ite_true,← show tail G d = head G (rev d) from rfl]
    apply mul_right_cancel₀ (mul_ne_zero (hn d) (hn (rev d)))
    field_simp [hn d,hn (rev d)]
    linear_combination -F (tail G d) * hr
  · simpa [flip,h] using he d

def decode (S : Finset E) (u : V → ℝ) (x : Dart E → ℝ) :=
  flip G S (fun v => exp (u v)) (fun d => exp (x d))

theorem decode_neg (S : Finset E) (u : V → ℝ) (x : Dart E → ℝ) (d : Dart E) :
    decode G S u x d < 0 ↔ d.1 ∈ S := by
  unfold decode flip
  split
  · exact iff_of_true (div_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) (exp_pos _)) ‹_›
  · exact iff_of_false (exp_pos _).not_gt ‹_›

theorem decode_ne (S : Finset E) (u : V → ℝ) (x : Dart E → ℝ) (d : Dart E) :
    decode G S u x d ≠ 0 := by
  unfold decode flip
  split <;> simp [exp_ne_zero]

theorem decode_signed (S : Finset E) (u : V → ℝ) (x : Dart E → ℝ) :
    EdgeSigned (decode G S u x) := by
  intro e
  rw [decode_neg,decode_neg]

variable [Fintype E] [DecidableEq V]

omit [DecidableEq V] in
theorem decode_sector (S : Finset E) (u : V → ℝ) (x : Dart E → ℝ) :
    negEdges (decode G S u x) = S := by
  ext e
  simp [negEdges,decode_neg]

theorem odd_diagonal {S : Finset E} (hs : Eulerian G S) (v : V) :
    1 ≤ |1 - (degreeIn G S v : ℝ)| := by
  have he : Even (degreeIn G S v) := by
    simpa only [degreeIn,incoming,filter_filter] using hs v
  obtain ⟨n,hn⟩ := he
  rw [hn]
  by_cases h : n = 0
  · simp [h]
  · have h' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    push_cast
    exact le_trans (by linarith) (neg_le_abs _)

theorem decode_field {b : V → ℝ} (hb : ∀ v, 0 < b v)
    {S : Finset E} (hs : Eulerian G S) (u : V → ℝ) (x : Dart E → ℝ) :
    (totalField G b (decode G S u x) = fun v => exp (u v)) ↔ fieldLog G b S x = u := by
  have hf := (totalField_pos_iff G hb (decode_ne G S u x) (decode_signed G S u x)).mpr
    (by rw [decode_sector]; exact hs)
  have hlog (v : V) : log (totalField G b (decode G S u x) v) =
      log (b v) + (∑ d ∈ incoming G v, signed S d (x d)) + degreeIn G S v * u v := by
    change log (b v * ∏ d ∈ incoming G v, decode G S u x d) = _
    have hn : ∀ d ∈ incoming G v, decode G S u x d ≠ 0 := fun d _ => decode_ne G S u x d
    rw [log_mul (hb v).ne' (prod_ne_zero_iff.mpr hn),log_prod hn,add_assoc]
    congr 1
    rw [degreeIn,← nsmul_eq_mul,← sum_const, sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hv := (mem_filter.mp hd).2
    by_cases h : d.1 ∈ S
    · simp [signed,decode,flip,h,hv,log_div (neg_ne_zero.mpr (exp_ne_zero _)) (exp_ne_zero _)]
      ring
    · simp [signed,decode,flip,h]
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro v
  have hn : 1 - (degreeIn G S v : ℝ) ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le zero_lt_one (odd_diagonal G hs v))
  rw [← log_injOn_pos.eq_iff (hf v) (exp_pos _),hlog,log_exp,fieldLog,div_eq_iff hn]
  constructor <;> intro h <;> linarith

omit [DecidableEq E] [Fintype E] [DecidableEq V] in
theorem positive_equations {a : E → ℝ} (ha : ∀ e, 0 < a e) (u : V → ℝ)
    (x : Dart E → ℝ) :
    edgeSystem G a (fun v => exp (u v)) (fun d => exp (x d)) ↔
      ∀ d, update (a d.1) (u (tail G d) - x (rev d)) = x d := by
  apply forall_congr'
  intro d
  have hp := ha d.1
  unfold update
  conv_rhs => rw [← exp_injective.eq_iff]
  rw [exp_log (by positivity),exp_sub,div_eq_iff (by positivity)]
  field_simp
  constructor <;> intro h <;> linarith

end IsingGraphCovers.PaperVII
