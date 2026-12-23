module

public import IsingGraphCovers.Paper07.Core
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-! Paper VII: weighted sup-norm contraction in log coordinates. -/
namespace IsingGraphCovers.PaperVII
open BP Finset
open scoped NNReal

private theorem weighted_fixedPoint {ι : Type} [Fintype ι]
    (F : (ι → ℝ) → ι → ℝ) (w q : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 ≤ q i) (hlt : ∀ i, q i < w i)
    (hF : ∀ x y : ι → ℝ, ∀ r : ℝ, 0 ≤ r → (∀ i, |x i - y i| ≤ w i * r) →
      ∀ i, |F x i - F y i| ≤ q i * r) : ∃! x, F x = x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, Subsingleton.elim .., fun _ _ => Subsingleton.elim ..⟩
  | inr h =>
    obtain ⟨j, _, hj⟩ := exists_max_image univ (fun i => q i / w i) univ_nonempty
    let K : ℝ≥0 := ⟨q j / w j, div_nonneg (hq j) (hw j).le⟩
    let up (x : ι → ℝ) := fun i => w i * x i
    let down (x : ι → ℝ) := fun i => x i / w i
    have inv (x) : up (down x) = x := by
      funext i
      exact mul_div_cancel₀ _ (hw i).ne'
    let T (x) := down (F (up x))
    have hc : ContractingWith K T := by
      refine ⟨show q j / w j < 1 from (div_lt_one (hw j)).2 (hlt j),
        LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      have hx (i) : |up x i - up y i| ≤ w i * dist x y := by
        dsimp [up]
        rw [← mul_sub, abs_mul, abs_of_pos (hw i), ← Real.dist_eq]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (hw i).le
      refine (dist_pi_le_iff (mul_nonneg K.val_nonneg dist_nonneg)).2 fun i => ?_
      change dist (F (up x) i / w i) (F (up y) i / w i) ≤ (K : ℝ) * dist x y
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hw i)]
      calc
        _ ≤ q i * dist x y / w i :=
          div_le_div_of_nonneg_right (hF _ _ _ dist_nonneg hx i) (hw i).le
        _ = q i / w i * dist x y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hj i (mem_univ i)) dist_nonneg
    let z := ContractingWith.fixedPoint T hc
    have hz : T z = z := hc.fixedPoint_isFixedPt
    refine ⟨up z, ?_, fun y hy => ?_⟩
    · exact (inv (F (up z))).symm.trans (congrArg up hz)
    · have he : T (down y) = down y := by simp only [T, inv, hy]
      exact (inv y).symm.trans (congrArg up (hc.fixedPoint_unique he))

variable {V E : Type}
section
variable (G : Graph V E) [Fintype E] [DecidableEq V] [DecidableEq E]

private theorem field_bound (b : V → ℝ) {S : Finset E} (hs : Eulerian G S)
    (w : Dart E → ℝ) (x y : Dart E → ℝ) (r : ℝ)
    (hxy : ∀ d, |x d - y d| ≤ w d * r) (v : V) :
    |fieldLog G b S x v - fieldLog G b S y v| ≤ (∑ d ∈ incoming G v, w d) * r := by
  have he : Even (degreeIn G S v) := by
    simpa [degreeIn, incoming, filter_filter] using hs v
  have hd : 1 ≤ |1 - (degreeIn G S v : ℝ)| := by
    by_cases hz : degreeIn G S v = 0
    · simp [hz]
    obtain ⟨k, hk⟩ := he
    have h2 : (2 : ℝ) ≤ degreeIn G S v := by
      exact_mod_cast (show 2 ≤ degreeIn G S v by omega)
    exact le_trans (by linarith) (neg_le_abs _)
  unfold fieldLog
  rw [← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib, abs_div, sum_mul]
  refine (div_le_self (abs_nonneg _) hd).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  refine sum_le_sum fun d _ => ?_
  by_cases hm : d.1 ∈ S
  · simp only [signed, ite_eq_left hm, neg_sub_neg, abs_sub_comm (y d) (x d)]
    exact hxy d
  · simpa [signed, hm] using hxy d

/-- The comparison argument depends only on the bound in the cavity coordinates. -/
public theorem unique_of_cavity_bound (b : V → ℝ) {S : Finset E} (hs : Eulerian G S)
    {t : E → ℝ} (ht : ∀ e, 0 < t e) (hlt : ∀ e, t e < 1) (hw : Weak G t)
    (F : (Dart E → ℝ) → Dart E → ℝ)
    (hF : ∀ x y d, |F x d - F y d| ≤ t d.1 *
      |(fieldLog G b S x (tail G d) - x (rev d)) -
       (fieldLog G b S y (tail G d) - y (rev d))|) : ∃! x, F x = x := by
  obtain ⟨p, hp, hrow⟩ := hw
  let w := edgeWeight G t p
  let row (v) := ∑ d ∈ incoming G v, w d
  have den (e) : 0 < 1 - t e ^ 2 := by nlinarith [ht e, hlt e]
  have pos (d) : 0 < w d := by
    exact div_pos (add_pos (mul_pos (ht _) (hp _))
      (mul_pos (pow_pos (ht _) _) (hp _))) (den _)
  have eq (d) : t d.1 * (p (tail G d) + w (rev d)) = w d := by
    simp only [w, edgeWeight, rev_edge, tail_rev, show head G (rev d) = tail G d from rfl]
    field_simp [(den d.1).ne']
    ring
  refine weighted_fixedPoint F w (fun d => t d.1 * (row (tail G d) + w (rev d))) pos
    (fun d => mul_nonneg (ht _).le (add_nonneg
      (sum_nonneg fun i _ => (pos i).le) (pos _).le)) (fun d => ?_) ?_
  · exact (mul_lt_mul_of_pos_left (add_lt_add_left (hrow _) _) (ht _)).trans_eq (eq d)
  intro x y r hr hxy d
  refine (hF x y d).trans ?_
  rw [mul_assoc, add_mul, sub_sub_sub_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (field_bound G b hs w x y r hxy _) (hxy _))) (ht _).le

end

public theorem unique_step (G : Graph V E) [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {a : E → ℝ} (b : V → ℝ) {S : Finset E} (hs : Eulerian G S)
    {t : E → ℝ} (ht : ∀ e, 0 < t e) (hlt : ∀ e, t e < 1) (hw : Weak G t)
    (hlip : ∀ e x y, |update (a e) x - update (a e) y| ≤ t e * |x-y|) :
    ∃! x, step G a b S x = x :=
  unique_of_cavity_bound G b hs ht hlt hw (step G a b S) fun _ _ d => hlip d.1 _ _

end IsingGraphCovers.PaperVII
