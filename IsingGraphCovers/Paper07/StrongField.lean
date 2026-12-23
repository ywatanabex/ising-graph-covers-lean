module

public import IsingGraphCovers.Paper07.Weak
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The explicit strong-field condition (S) of Paper VII. A fixed point in
log coordinates has bounded messages. On this box the argument of each
update stays on one ray, determined by the field and the sign sector. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVII
open BP Real Finset

/-- Edge bound for the derivative on the strong-field rays. -/
def edgeSlope (J L : ℝ) : ℝ :=
  sinh (2 * |J|) / (cosh (2 * |J|) + cosh (2 * (L - |J|)))

theorem edgeSlope_pos {J : ℝ} (h : J ≠ 0) (L : ℝ) : 0 < edgeSlope J L :=
  div_pos (sinh_pos_iff.mpr (by have := abs_pos.mpr h; positivity))
    (add_pos (cosh_pos _) (cosh_pos _))

theorem edgeSlope_lt_one (J L : ℝ) : edgeSlope J L < 1 :=
  (div_lt_one (add_pos (cosh_pos _) (cosh_pos _))).mpr
    ((sinh_lt_cosh _).trans (lt_add_of_pos_right _ (cosh_pos _)))

variable {V E : Type} (G : Graph V E) [Fintype E] [DecidableEq V]

/-- Maximum edge bound, with value zero when there are no edges. -/
def delta (J : E → ℝ) (L : ℝ) : ℝ :=
  if h : (univ : Finset E).Nonempty then univ.sup' h (fun e => edgeSlope (J e) L) else 0

theorem delta_lt_one (J : E → ℝ) (L : ℝ) : delta J L < 1 := by
  unfold delta
  split
  · exact (sup'_lt_iff _).mpr fun e _ => edgeSlope_lt_one _ _
  · exact zero_lt_one

theorem le_delta (J : E → ℝ) (L : ℝ) (e : E) : edgeSlope (J e) L ≤ delta J L := by
  rw [delta, dite_eq_left (show (univ : Finset E).Nonempty from ⟨e, mem_univ _⟩)]
  exact le_sup' (fun i => edgeSlope (J i) L) (mem_univ e)

/-- The vertex test is local. Its last argument is the actual field at the vertex. -/
def largeField (J : E → ℝ) (L : ℝ) (v : V) (h : ℝ) : Prop :=
  (∑ d ∈ incoming G v, |J d.1|) + max 1 (((incoming G v).card : ℝ) - 1) * L < |h|

theorem largeField_lift {M : ℕ} (w : Wiring E M) (J : E → ℝ) (L : ℝ)
    (x : V × Fin M) (h : ℝ) :
    largeField (G.lift w) (fun e => J e.1) L x h ↔ largeField G J L x.1 h := by
  unfold largeField
  rw [incoming_card_lift G w]
  suffices (∑ d ∈ incoming (G.lift w) x, |J d.1.1|) =
      ∑ d ∈ incoming G x.1, |J d.1| by rw [this]
  rw [← sum_coe_sort, ← sum_coe_sort (incoming G x.1)]
  exact Fintype.sum_equiv (incomingEquiv G w x) _ _ fun _ => rfl

section
variable [Fintype V]

def maxDegree := univ.sup (fun v => (incoming G v).card)

/-- Only these two tests in (S) concern the base. -/
structure Strong (J : E → ℝ) (L : ℝ) : Prop where
  above : ∀ e, |J e| < L
  small : (maxDegree G : ℝ) * delta J L / (1 - delta J L) < 1

theorem slope_comparison {J : E → ℝ} {L : ℝ} (hJ : ∀ e, J e ≠ 0)
    (hs : Strong G J L) : Weak G (fun e => edgeSlope (J e) L) := by
  have h := (div_lt_one (sub_pos.mpr (delta_lt_one J L))).mp hs.small
  apply weak_of_degree_le G (D := maxDegree G)
    (fun v => le_sup (f := fun i => (incoming G i).card) (mem_univ v))
    (fun e => (edgeSlope_pos (hJ e) L).le)
  intro e
  refine (mul_le_mul_of_nonneg_left (le_delta J L e)
    (show 0 ≤ (maxDegree G : ℝ) + 1 by positivity)).trans_lt ?_
  linarith
end

/-- Projection to the ray of sign m and inner radius r. -/
def onRay (m r x : ℝ) := if 0 ≤ m then max x r else -max (-x) r

theorem onRay_eq_self {m r x : ℝ} (h : |x - m| + r ≤ |m|) :
    onRay m r x = x := by
  unfold onRay
  split
  · rename_i hm
    rw [abs_of_nonneg hm] at h
    exact max_eq_left (by linarith [neg_le_abs (x - m)])
  · rename_i hm
    rw [abs_of_neg (lt_of_not_ge hm)] at h
    rw [max_eq_left (by linarith [le_abs_self (x - m)] : r ≤ -x), neg_neg]

theorem onRay_lipschitz {J L : ℝ} (hL : |J| < L) (m x y : ℝ) :
    let g := fun s => update (exp (2 * J)) (onRay m (2 * (L - |J|)) s)
    |g x - g y| ≤ edgeSlope J L * |x - y| := by
  have hn : 0 ≤ edgeSlope J L := div_nonneg (sinh_nonneg_iff.mpr (by positivity))
    (add_pos (cosh_pos _) (cosh_pos _)).le
  dsimp only [onRay]
  split
  · exact (update_lipschitz_strong hL (.inl ⟨le_max_right _ _, le_max_right _ _⟩)).trans
      (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs _ _ _) hn)
  · refine (update_lipschitz_strong hL (.inr ⟨neg_le_neg (le_max_right _ _),
      neg_le_neg (le_max_right _ _)⟩)).trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [neg_sub_neg, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [neg_sub_neg, abs_sub_comm])

variable [DecidableEq E]

private theorem diagonal_upper (S : Finset E) (v : V) :
    |1 - (degreeIn G S v : ℝ)| ≤ max 1 (((incoming G v).card : ℝ) - 1) := by
  have h : (degreeIn G S v : ℝ) ≤ (incoming G v).card := by
    exact_mod_cast (card_filter_le (incoming G v) (fun d => d.1 ∈ S))
  rw [abs_le]
  constructor
  · linarith [le_max_right (1 : ℝ) (((incoming G v).card : ℝ) - 1)]
  · exact (sub_le_self 1 (by positivity)).trans (le_max_left _ _)

/-- The signed centre of the allowed interval for the doubled vertex field. -/
def fieldCentre (S : Finset E) (h : V → ℝ) (v : V) :=
  2 * h v / (1 - (degreeIn G S v : ℝ))

def inBox (J : E → ℝ) (x : Dart E → ℝ) : Prop := ∀ d, |x d| ≤ 2 * |J d.1|

theorem inBox_of_step {J : E → ℝ} (b : V → ℝ) (S : Finset E) {x : Dart E → ℝ}
    (hx : step G (fun e => exp (2 * J e)) b S x = x) : inBox J x := by
  intro d
  conv_lhs => rw [← hx]
  exact (abs_update_le (exp_pos _) _).trans_eq (by
    rw [log_exp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)])

/-- Every allowed cavity argument lies on its prescribed ray. This uses
the local degree, including at vertices of degree one. -/
theorem cavity_margin {J : E → ℝ} {h : V → ℝ} {L : ℝ} (hL : ∀ e, |J e| < L)
    (hf : ∀ v, largeField G J L v (h v)) {S : Finset E} (hs : Eulerian G S)
    {x : Dart E → ℝ} (hx : inBox J x) (d : Dart E) :
    let v := tail G d
    let u := fieldLog G (fun i => exp (2 * h i)) S x v
    |(u - x (rev d)) - fieldCentre G S h v| + 2 * (L - |J d.1|) ≤
      |fieldCentre G S h v| := by
  let v := tail G d
  let D := 1 - (degreeIn G S v : ℝ)
  let A := ∑ i ∈ incoming G v, signed S i (x i)
  let B := ∑ i ∈ incoming G v, |J i.1|
  have hd : 0 < |D| := zero_lt_one.trans_le (odd_diagonal G hs v)
  have hA : |A| ≤ 2 * B := by
    unfold B
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    unfold signed
    split <;> simpa using hx i
  have hsize : B + |D| * L < |h v| :=
    lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right (diagonal_upper G S v)
      ((abs_nonneg _).trans (hL d.1).le)) _) (hf v)
  change |(fieldLog G _ S x v - x (rev d)) - fieldCentre G S h v| + _ ≤ _
  rw [sub_right_comm, fieldLog, fieldCentre, log_exp, ← sub_div, add_sub_cancel_left, abs_div]
  refine add_le_add_left (abs_sub _ _) _ |>.trans ?_
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : |A| / |D| + 2 * L ≤ 2 * |h v| / |D| := by
    rw [le_div_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have h₂ : |x (rev d)| ≤ 2 * |J d.1| := hx _
  change |A| / |D| + |x (rev d)| + _ ≤ 2 * |h v| / |D|
  linarith

/-- Extend the update to a global contraction by projecting its scalar
arguments to their rays. Both updates take values in the same box and
agree throughout that box, so their fixed points coincide. -/
theorem unique_step_strong [Fintype V] {J : E → ℝ} {h : V → ℝ} {L : ℝ}
    (hJ : ∀ e, J e ≠ 0) (hL : ∀ e, |J e| < L)
    (hw : Weak G (fun e => edgeSlope (J e) L))
    (hf : ∀ v, largeField G J L v (h v)) {S : Finset E} (hs : Eulerian G S) :
    ∃! x, step G (fun e => exp (2 * J e)) (fun v => exp (2 * h v)) S x = x := by
  let a := fun e => exp (2 * J e)
  let b := fun v => exp (2 * h v)
  let T (x : Dart E → ℝ) (d : Dart E) :=
    update (a d.1) (onRay (fieldCentre G S h (tail G d)) (2 * (L - |J d.1|))
      (fieldLog G b S x (tail G d) - x (rev d)))
  have agree (x) (hx : inBox J x) : T x = step G a b S x := by
    funext d
    exact congrArg (update (a d.1)) (onRay_eq_self (cavity_margin G hL hf hs hx d))
  have into (x) : inBox J (T x) := by
    intro d
    exact (abs_update_le (exp_pos _) _).trans_eq (by
      rw [log_exp, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)])
  obtain ⟨x, hx, hu⟩ := unique_of_cavity_bound G b hs
    (fun e => edgeSlope_pos (hJ e) L) (fun e => edgeSlope_lt_one (J e) L) hw T
    (fun _ _ d => onRay_lipschitz (hL d.1) _ _ _)
  refine ⟨x, (agree x (hx ▸ into x)).symm.trans hx, fun y hy => hu y ?_⟩
  exact (agree y (inBox_of_step G b S hy)).trans hy

/-- At an actual solution, the derivative of the original scalar update
is bounded by the edge slope. No derivative of the projection is needed. -/
theorem slope_at_fixedPoint {J : E → ℝ} {h : V → ℝ} {L : ℝ}
    (hL : ∀ e, |J e| < L) (hf : ∀ v, largeField G J L v (h v))
    {S : Finset E} (hs : Eulerian G S) {x : Dart E → ℝ}
    (hx : step G (fun e => exp (2 * J e)) (fun v => exp (2 * h v)) S x = x) (d : Dart E) :
    updateSlope (exp (2 * J d.1))
      (fieldLog G (fun v => exp (2 * h v)) S x (tail G d) - x (rev d)) ≤
        edgeSlope (J d.1) L := by
  let r := 2 * (L - |J d.1|)
  let m := fieldCentre G S h (tail G d)
  let z := fieldLog G (fun v => exp (2 * h v)) S x (tail G d) - x (rev d)
  have hm : |z - m| + r ≤ |m| := cavity_margin G hL hf hs (inBox_of_step G _ S hx) d
  have hr : 0 < r := mul_pos (by norm_num) (sub_pos.mpr (hL d.1))
  have hz : |r| ≤ |z| := by
    rw [abs_of_pos hr]
    have hsub := abs_sub_abs_le_abs_sub m z
    rw [abs_sub_comm m] at hsub
    linarith
  refine (updateSlope_mono _ hz).trans_eq ?_
  have he : 2 * |J d.1| = |2 * J d.1| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [updateSlope, log_exp, edgeSlope, he, ← abs_sinh, cosh_abs]

variable [Fintype V]

private theorem counts_with_slopes {J : E → ℝ} {h : V → ℝ} {L : ℝ}
    (hJ : ∀ e, J e ≠ 0) (hL : ∀ e, |J e| < L)
    (hw : Weak G (fun e => edgeSlope (J e) L))
    (hf : ∀ v, largeField G J L v (h v)) :
    RootCounts G (fun e => exp (2 * J e)) (fun v => exp (2 * h v)) := by
  refine counts_of_steps G (fun _ => exp_pos _) (fun e => ?_) (fun _ => exp_pos _)
    (fun _ hs => unique_step_strong G hJ hL hw hf hs) ?_
  · exact mt (exp_eq_one_iff _).mp (mul_ne_zero two_ne_zero (hJ e))
  · exact jacobian_bijective_of_slope G (fun _ => exp_pos _) (fun _ => exp_pos _)
      (fun e => edgeSlope_pos (hJ e) L) (fun e => edgeSlope_lt_one (J e) L) hw
      (fun _ hs _ hl => slope_at_fixedPoint G hL hf hs hl)

/-- The strong-field result on a single graph, possibly disconnected. -/
theorem counts_of_strong {J : E → ℝ} {h : V → ℝ} {L : ℝ}
    (hJ : ∀ e, J e ≠ 0) (hs : Strong G J L)
    (hf : ∀ v, largeField G J L v (h v)) :
    RootCounts G (fun e => exp (2 * J e)) (fun v => exp (2 * h v)) :=
  counts_with_slopes G hJ hs.above (slope_comparison G hJ hs) hf

variable {M : ℕ}

/-- Test the slope bound only on the base and the field at each vertex
of the lift. The comparison vector and the incident edge sums pull back. -/
theorem strong_on_lift (w : Wiring E M) {J : E → ℝ} {h : V × Fin M → ℝ} {L : ℝ}
    (hJ : ∀ e, J e ≠ 0) (hs : Strong G J L)
    (hf : ∀ x : V × Fin M, largeField G J L x.1 (h x)) :
    RootCounts (G.lift w) (fun e => exp (2 * J e.1)) (fun v => exp (2 * h v)) :=
  counts_with_slopes (G.lift w) (J := fun e => J e.1) (h := h)
    (fun e => hJ e.1) (fun e => hs.above e.1)
    (weak_lift G (slope_comparison G hJ hs) w)
    (fun x => (largeField_lift G w J L x (h x)).mpr (hf x))

/-- Proposition 3.2 under (S), with arbitrary sheet-dependent field signs. -/
theorem proposition32_strong [NeZero M] (hG : G.support.Connected) (w : Wiring E M)
    {J : E → ℝ} {h : V × Fin M → ℝ} {L : ℝ}
    (hJ : ∀ e, J e ≠ 0) (hs : Strong G J L)
    (hf : ∀ x : V × Fin M, largeField G J L x.1 (h x)) :
    let a := fun e : E × Fin M => exp (2 * J e.1)
    let b := fun v => exp (2 * h v)
    RootCounts (G.lift w) a b ∧
      log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
        (G.cycleRank : ℝ) - 1 + ((G.lift w).components : ℝ) / M := by
  have hc := strong_on_lift G w hJ hs hf
  exact ⟨hc, log_rate_connected G hG w hc⟩

/-- Paper VII, Proposition 3.2. The only alternatives are the spectral
test (W) and the explicit hyperbolic and local field inequalities (S). -/
theorem proposition32 [NeZero M] (hG : G.support.Connected) (w : Wiring E M)
    {J : E → ℝ} (hJ : ∀ e, J e ≠ 0) (h : V × Fin M → ℝ)
    (test : radius (comparison G (fun e => |tanh (J e)|)) < 1 ∨
      ∃ L : ℝ, Strong G J L ∧ ∀ x : V × Fin M, largeField G J L x.1 (h x)) :
    let a := fun e : E × Fin M => exp (2 * J e.1)
    let b := fun v => exp (2 * h v)
    RootCounts (G.lift w) a b ∧
      log (Nat.card (RealRoot (G.lift w) a b) : ℝ) / log 2 / M =
        (G.cycleRank : ℝ) - 1 + ((G.lift w).components : ℝ) / M := by
  rcases test with hw | ⟨L, hs, hf⟩
  · exact proposition32_weak G hG w hJ hw h
  · exact proposition32_strong G hG w hJ hs hf

end IsingGraphCovers.PaperVII
