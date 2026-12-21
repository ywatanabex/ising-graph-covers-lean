module
public import IsingGraphCovers.Paper01.Pieces

/-! The two constant configurations and a uniform estimate on every other
configuration of a connected finite ferromagnet. The field may have either sign. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (J : E → ℝ) (h : ℝ)

def ground (_G : Graph V E) (J : E → ℝ) (h : ℝ) : ℝ := (∑ e, J e) + (Fintype.card V:ℝ) * |h|

def pair (n : ℕ) := log (1 + exp (-2 * (n:ℝ) * |h|))

theorem pair_pos (n : ℕ) : 0 < pair h n := log_pos (by linarith [exp_pos (-2*n*|h|)])

theorem pair_mono {n k : ℕ} (hkn : n ≤ k) : pair h k ≤ pair h n := by
  apply log_le_log (by positivity)
  apply add_le_add le_rfl
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn : (n:ℝ) ≤ k) (abs_nonneg h)]

def term (s : Spin V) :=
  exp (G.interaction J s + ∑ v, h * sign (s v) - ground G J h)

theorem normalized : exp (log (G.Z J (fun _ => h)) - ground G J h) = ∑ s, term G J h s := by
  rw [exp_sub,exp_log (G.Z_pos ..),Graph.Z,Finset.sum_div]
  simp only [term,exp_sub]

omit [DecidableEq V] in
theorem constants :
    term G J h (fun _ => false) + term G J h (fun _ => true) =
      exp (pair h (Fintype.card V)) := by
  simp only [term, Graph.interaction,sign,Bool.false_eq_true,↓reduceIte,mul_neg,mul_one,neg_neg,
    sum_const,card_univ,nsmul_eq_mul,ground,pair,exp_log (by positivity : 0 < 1 +
      exp (-2 * (Fintype.card V:ℝ) * |h|))]
  rcases le_total 0 h with hp|hp
  · rw [abs_of_nonneg hp]
    ring_nf
    simp [add_comm]
  · rw [abs_of_nonpos hp]
    ring_nf
    simp

theorem ground_lower (hv : Nonempty V) :
    ground G J h + pair h (Fintype.card V) ≤ log (G.Z J (fun _ => h)) := by
  rw [← le_sub_iff_add_le',← exp_le_exp,normalized,← constants G J h]
  have ne : (fun _ : V => false) ≠ fun _ => true :=
    fun e => Bool.false_ne_true (congrFun e (Classical.choice hv))
  have low := Finset.sum_le_sum_of_subset_of_nonneg (f := term G J h)
    (Finset.subset_univ ({fun _ : V => false, fun _ => true} : Finset (Spin V)))
    (fun _ _ _ => (exp_pos _).le)
  rw [Finset.sum_pair ne] at low
  exact low

omit [DecidableEq V] in
private theorem nonconstant (hc : G.support.Connected)
    {L : ℝ} (hp : 0 ≤ L) (hJ : ∀ e, L ≤ J e)
    {s : Spin V} (hf : s ≠ fun _ => false) (ht : s ≠ fun _ => true) :
    term G J h s ≤ exp (-2*L) := by
  have hex : ∃ e, s (G.src e) ≠ s (G.dst e) := by
    by_contra! he
    let v := Classical.choice hc.nonempty
    have e : s = fun _ => s v :=
      funext fun u => Piece.along G s he (hc.preconnected u v)
    cases t : s v <;> rw [t] at e
    · exact hf e
    · exact ht e
  obtain ⟨a,ha⟩ := hex
  let gap := fun e => J e - J e * sign (s (G.src e)) * sign (s (G.dst e))
  have hg : 2*L ≤ ∑ e, gap e := by
    refine le_trans ?_ (single_le_sum (f := gap) ?_ (mem_univ a))
    · unfold gap
      cases h1 : s (G.src a) <;> cases h2 : s (G.dst a) <;>
        simp [h1,h2,sign] at ha ⊢ <;> linarith [hJ a]
    intro e _
    unfold gap
    cases h1 : s (G.src e) <;> cases h2 : s (G.dst e) <;>
      simp [sign] <;> linarith [hJ e]
  have field : ∑ v, h * sign (s v) ≤ (Fintype.card V:ℝ)*|h| := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun v => h * sign (s v))
      (g := fun _ => |h|) (fun v _ => by
        cases s v
        · simpa [sign] using neg_le_abs h
        · simpa [sign] using le_abs_self h)
  unfold gap at hg
  rw [Finset.sum_sub_distrib] at hg
  rw [term,exp_le_exp]
  unfold Graph.interaction ground
  linarith

theorem ground_upper (hc : G.support.Connected)
    {L : ℝ} (hp : 0 ≤ L) (hJ : ∀ e, L ≤ J e)
    {K n : ℕ} (hu : Fintype.card V ≤ K) (hl : n ≤ Fintype.card V) :
    log (G.Z J (fun _ => h)) ≤ ground G J h + pair h n + 2^K * exp (-2*L) := by
  let a : Spin V := fun _ => false
  let b : Spin V := fun _ => true
  let f := term G J h
  have bound : ∑ s, f s ≤ exp (pair h n) + 2^K * exp (-2*L) := by
    have bb (s : Spin V) : f s ≤ (if s = a then f a else 0) +
        (if s = b then f b else 0) + exp (-2*L) := by
      have ha : 0 < f a := exp_pos _
      have hb : 0 < f b := exp_pos _
      by_cases e : s = a
      · subst s; rw [ite_eq_left rfl]; split <;> linarith [exp_pos (-2*L)]
      by_cases e' : s = b
      · subst s; rw [ite_eq_left (show b = b from rfl)]; split <;> linarith [exp_pos (-2*L)]
      simp only [ite_eq_right e,ite_eq_right e',zero_add]
      exact nonconstant G J h hc hp hJ e e'
    refine (Finset.sum_le_sum (fun s _ => bb s)).trans ?_
    rw [sum_add_distrib,sum_add_distrib]
    simp only [sum_ite_eq',Finset.mem_univ,↓reduceIte,sum_const,card_univ,nsmul_eq_mul,
      Spin,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact add_le_add ((constants G J h).le.trans (exp_le_exp.mpr (pair_mono h hl)))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) (exp_pos _).le)
  let y := 2^K * exp (-2*L)
  have hy : 0 ≤ y := by unfold y; positivity
  rw [add_assoc,← sub_le_iff_le_add',← exp_le_exp,normalized,exp_add]
  apply bound.trans
  have h1 := one_le_exp_iff.mpr (pair_pos h n).le
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp y) (exp_pos (pair h n)).le,
    mul_le_mul_of_nonneg_right h1 hy]

end IsingGraphCovers.Cold
