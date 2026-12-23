module

public import IsingGraphCovers.Paper03.Switch
public import IsingGraphCovers.Common.Ensemble

/-! Local rewiring, detailed balance and the finite stationary-flow bound. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Chain
open Finset Real

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-! ### Finite kernels and the bottleneck bound -/

/-- A stochastic kernel: nonnegative entries, rows summing to one. -/
structure Stochastic (P : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1

/-- `μ` is stationary for `P` (no normalisation of `μ` is required). -/
def Stationary (P : Ω → Ω → ℝ) (μ : Ω → ℝ) : Prop := ∀ y, ∑ x, μ x * P x y = μ y

/-- Detailed balance with respect to the weights `μ`. -/
def Reversible (P : Ω → Ω → ℝ) (μ : Ω → ℝ) : Prop := ∀ x y, μ x * P x y = μ y * P y x

omit [DecidableEq Ω] in
theorem Reversible.stationary {P : Ω → Ω → ℝ} {μ : Ω → ℝ} (hP : Stochastic P)
    (hr : Reversible P μ) : Stationary P μ := by
  intro y
  simp_rw [hr _ y, ← mul_sum, hP.row, mul_one]

/-- The `k`-step kernel. -/
def power (P : Ω → Ω → ℝ) : ℕ → Ω → Ω → ℝ
  | 0 => fun x y => if x = y then 1 else 0
  | k + 1 => fun x y => ∑ z, power P k x z * P z y

/-- Stationary one-step probability flow out of `S`. -/
def flow (P : Ω → Ω → ℝ) (μ : Ω → ℝ) (S : Finset Ω) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, μ x * P x y

/-- Probability of being outside `S` after `k` steps from `x`. -/
def escape (P : Ω → Ω → ℝ) (S : Finset Ω) (k : ℕ) (x : Ω) : ℝ :=
  ∑ y ∈ Sᶜ, power P k x y

/-- Mass at `z` after `k` steps from the restriction of `μ` to `S`. -/
private def restricted (P : Ω → Ω → ℝ) (μ : Ω → ℝ) (S : Finset Ω) (k : ℕ) (z : Ω) : ℝ :=
  ∑ x ∈ S, μ x * power P k x z

private theorem restricted_succ (P : Ω → Ω → ℝ) (μ : Ω → ℝ) (S : Finset Ω) (k : ℕ)
    (y : Ω) : restricted P μ S (k + 1) y = ∑ z, restricted P μ S k z * P z y := by
  simp only [restricted, power, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem restricted_le {P : Ω → Ω → ℝ} {μ : Ω → ℝ} (hP : Stochastic P)
    (hμ : ∀ x, 0 ≤ μ x) (hs : Stationary P μ) (S : Finset Ω) :
    ∀ k z, 0 ≤ restricted P μ S k z ∧ restricted P μ S k z ≤ μ z := by
  intro k
  induction k with
  | zero =>
    intro z
    simp only [restricted, power, mul_ite, mul_one, mul_zero, sum_ite_eq']
    split <;> simp [hμ z]
  | succ k ih =>
    intro y
    rw [restricted_succ]
    refine ⟨sum_nonneg fun z _ => mul_nonneg (ih z).1 (hP.nonneg _ _), ?_⟩
    rw [← hs y]
    exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (ih z).2 (hP.nonneg _ _)

private theorem out_le_one {P : Ω → Ω → ℝ} (hP : Stochastic P) (S : Finset Ω) (z : Ω) :
    ∑ y ∈ Sᶜ, P z y ≤ 1 := by
  rw [← hP.row z]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hP.nonneg z y

/-- The `μ`-weighted escape probability from `S`
after `k` steps is at most `k` times the stationary flow out of `S`. -/
theorem escape_le {P : Ω → Ω → ℝ} {μ : Ω → ℝ} (hP : Stochastic P) (hμ : ∀ x, 0 ≤ μ x)
    (hs : Stationary P μ) (S : Finset Ω) (k : ℕ) :
    ∑ x ∈ S, μ x * escape P S k x ≤ k * flow P μ S := by
  have key : ∀ k, ∑ y ∈ Sᶜ, restricted P μ S k y ≤ k * flow P μ S := by
    intro k
    induction k with
    | zero => simp [restricted, power]
    | succ k ih =>
      have hb := restricted_le hP hμ hs S k
      simp_rw [restricted_succ]
      rw [sum_comm, ← sum_add_sum_compl S]
      have h1 : ∑ z ∈ S, ∑ y ∈ Sᶜ, restricted P μ S k z * P z y ≤ flow P μ S := by
        unfold flow
        exact sum_le_sum fun z _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hb z).2 (hP.nonneg _ _)
      have h2 : ∑ z ∈ Sᶜ, ∑ y ∈ Sᶜ, restricted P μ S k z * P z y ≤
          ∑ z ∈ Sᶜ, restricted P μ S k z := by
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum]
        exact mul_le_of_le_one_right (hb z).1 (out_le_one hP S z)
      push_cast
      linarith
  have := key k
  simp only [restricted] at this
  rw [sum_comm] at this
  simpa [escape, mul_sum] using this

/-- Finite form: if the stationary mass of `S` is positive, some
starting point in `S` has escape probability at most `k F / μ(S)`. -/
theorem exists_slow_start {P : Ω → Ω → ℝ} {μ : Ω → ℝ} (hP : Stochastic P)
    (hμ : ∀ x, 0 ≤ μ x) (hs : Stationary P μ) (S : Finset Ω)
    (hS : 0 < ∑ x ∈ S, μ x) (k : ℕ) :
    ∃ x ∈ S, escape P S k x ≤ k * flow P μ S / ∑ x ∈ S, μ x := by
  by_contra hc
  push Not at hc
  have h := escape_le hP hμ hs S k
  have hlt : k * flow P μ S < ∑ x ∈ S, μ x * escape P S k x := by
    obtain ⟨x0, hx0, hpx0⟩ := exists_pos_of_sum_zero_of_exists_nonzero_aux hS
    calc (k : ℝ) * flow P μ S
        = ∑ x ∈ S, μ x * (k * flow P μ S / ∑ x ∈ S, μ x) := by
          rw [← sum_mul, mul_div_cancel₀ _ hS.ne']
      _ < ∑ x ∈ S, μ x * escape P S k x :=
          sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hc x hx).le (hμ x))
            ⟨x0, hx0, mul_lt_mul_of_pos_left (hc x0 hx0) hpx0⟩
  linarith
where
  exists_pos_of_sum_zero_of_exists_nonzero_aux {S : Finset Ω} (hS : 0 < ∑ x ∈ S, μ x) :
      ∃ x ∈ S, 0 < μ x := by
    by_contra hn
    push Not at hn
    exact (sum_nonpos hn).not_gt hS

/-- Finite bottleneck bound for the mixing time. Let `μ` be a
stationary probability vector, `S` a set with `0 < μ(S) ≤ 1/2` and stationary
flow `F` out of `S`. If `4 k F < μ(S)` then some starting point is at distance
more than `1/4` from `μ` after `k` steps, witnessed by the event `Sᶜ`. Hence
`t_mix(1/4) ≥ μ(S)/(4F)`. -/
theorem bottleneck {P : Ω → Ω → ℝ} {μ : Ω → ℝ} (hP : Stochastic P)
    (hμ : ∀ x, 0 ≤ μ x) (hsum : ∑ x, μ x = 1) (hs : Stationary P μ) (S : Finset Ω)
    (hS : 0 < ∑ x ∈ S, μ x) (hhalf : ∑ x ∈ S, μ x ≤ 1 / 2) (k : ℕ)
    (hk : 4 * (k * flow P μ S) < ∑ x ∈ S, μ x) :
    ∃ x ∈ S, 1 / 4 < ∑ y ∈ Sᶜ, μ y - ∑ y ∈ Sᶜ, power P k x y := by
  obtain ⟨x, hx, he⟩ := exists_slow_start hP hμ hs S hS k
  refine ⟨x, hx, ?_⟩
  have hc : ∑ y ∈ Sᶜ, μ y = 1 - ∑ x ∈ S, μ x := by
    rw [← hsum, ← sum_add_sum_compl S μ]; ring
  have : k * flow P μ S / ∑ x ∈ S, μ x < 1 / 4 := by
    rw [div_lt_iff₀ hS]; linarith
  unfold escape at he
  linarith

/-! ### Metropolis kernels -/

/-- Off-diagonal Metropolis transition: propose with `K`, accept with
probability `min 1 (W y / W x)`. -/
def offDiag (K : Ω → Ω → ℝ) (W : Ω → ℝ) (x y : Ω) : ℝ :=
  if y = x then 0 else K x y * min 1 (W y / W x)

/-- Metropolis kernel; the rejected mass stays at `x`. -/
def metropolis (K : Ω → Ω → ℝ) (W : Ω → ℝ) (x y : Ω) : ℝ :=
  offDiag K W x y + if y = x then 1 - ∑ z, offDiag K W x z else 0

variable {K : Ω → Ω → ℝ} {W : Ω → ℝ}

/-- A symmetric substochastic proposal. -/
structure Proposal (K : Ω → Ω → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  row : ∀ x, ∑ y, K x y ≤ 1

theorem metropolis_stochastic (hK : Proposal K) (hW : ∀ x, 0 < W x) :
    Stochastic (metropolis K W) := by
  have off_nonneg (x y : Ω) : 0 ≤ offDiag K W x y := by
    unfold offDiag; split
    · exact le_rfl
    · exact mul_nonneg (hK.nonneg x y) (le_min zero_le_one (div_pos (hW y) (hW x)).le)
  have off_le (x y : Ω) : offDiag K W x y ≤ K x y := by
    unfold offDiag; split
    · exact hK.nonneg x y
    · exact mul_le_of_le_one_right (hK.nonneg x y) (min_le_left _ _)
  have off_row (x : Ω) : ∑ z, offDiag K W x z ≤ 1 :=
    (sum_le_sum fun z _ => off_le x z).trans (hK.row x)
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · unfold metropolis; split
    · linarith [off_nonneg x y, off_row x]
    · linarith [off_nonneg x y]
  · simp only [metropolis, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    ring

private theorem weight_min {a c : ℝ} (hc : 0 < c) : c * min 1 (a / c) = min c a := by
  rw [mul_min_of_nonneg _ _ hc.le, mul_one, mul_div_cancel₀ _ hc.ne']

/-- Detailed balance of the Metropolis kernel for the weights `W`. -/
theorem metropolis_reversible (hK : Proposal K) (hW : ∀ x, 0 < W x) :
    Reversible (metropolis K W) W := by
  intro x y
  by_cases h : y = x
  · subst h; rfl
  · have h' : x ≠ y := fun e => h e.symm
    simp only [metropolis, offDiag, h, h', ite_false, add_zero]
    rw [mul_left_comm, weight_min (hW x), mul_left_comm (W y), weight_min (hW y),
      hK.symm x y, min_comm]

/-! ### The switch chain on wirings -/

variable {V E : Type} [Fintype E] [DecidableEq E] {M : ℕ}

/-- Number of moves `(e,i,j)` turning `w` into `w'`. -/
def switchCount (w w' : Wiring E M) : ℕ :=
  (univ.filter fun p : E × Fin M × Fin M => Wiring.switch w p.1 p.2.1 p.2.2 = w').card

theorem switchCount_symm (w w' : Wiring E M) : switchCount w w' = switchCount w' w := by
  unfold switchCount
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro rfl; exact Wiring.switch_twice _ _ _ _
  · rintro rfl; exact Wiring.switch_twice _ _ _ _

/-- Uniform switch proposal restricted to wirings satisfying `C`. Proposals
leaving `{w // C w}` are not listed and therefore rejected. -/
def switchProposal (C : Wiring E M → Prop) (w w' : {w // C w}) : ℝ :=
  switchCount w.val w'.val / (Fintype.card E * M ^ 2 : ℕ)

variable (C : Wiring E M → Prop) [DecidablePred C]

private theorem sum_switchCount_le (w : Wiring E M) :
    ∑ w' : {w // C w}, switchCount w w'.val ≤ Fintype.card E * M ^ 2 := by
  classical
  have h : ∀ w' : {w // C w}, switchCount w w'.val =
      ∑ p : E × Fin M × Fin M, if Wiring.switch w p.1 p.2.1 p.2.2 = w'.val then 1 else 0 := by
    intro w'; simp [switchCount]
  simp_rw [h]
  rw [sum_comm]
  have hc : Fintype.card E * M ^ 2 = ∑ _p : E × Fin M × Fin M, 1 := by
    rw [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, sq]
  rw [hc]
  refine sum_le_sum fun p _ => ?_
  rw [sum_boole]
  apply card_le_one.mpr
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  exact Subtype.ext (ha.symm.trans hb)

theorem switchProposal_proposal : Proposal (switchProposal (M := M) C) := by
  refine ⟨fun _ _ => by unfold switchProposal; positivity, fun x y => ?_, fun x => ?_⟩
  · simp [switchProposal, switchCount_symm]
  · unfold switchProposal
    rw [← sum_div]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast sum_switchCount_le C x.val

variable [Fintype V] [DecidableEq V] (G : Graph V E) (J : E → ℝ) (h : V → ℝ)

/-- The weight `Z_H^q` of the replica-tilted ensemble. -/
def weight (q : ℝ) (w : Wiring E M) : ℝ := exp (q * log (G.coverZ J h w))

/-- The switch chain on `{w // C w}` with stationary weights `Z^q`. For the
connected ensemble take `C w := (G.lift w).support.Connected`. -/
def switchChain (q : ℝ) : {w // C w} → {w // C w} → ℝ :=
  metropolis (switchProposal C) fun w => weight G J h q w.val

theorem switchChain_stochastic (q : ℝ) : Stochastic (switchChain C G J h q) :=
  metropolis_stochastic (switchProposal_proposal C) fun _ => exp_pos _

/-- Detailed balance of the switch chain for the weights `Z^q`. -/
theorem switchChain_reversible (q : ℝ) :
    Reversible (switchChain C G J h q) fun w => weight G J h q w.val :=
  metropolis_reversible (switchProposal_proposal C) fun _ => exp_pos _

theorem switchChain_stationary (q : ℝ) :
    Stationary (switchChain C G J h q) fun w => weight G J h q w.val :=
  (switchChain_reversible C G J h q).stationary (switchChain_stochastic C G J h q)

/-- Acceptance of a single switch on the edge `e` is at least
`exp (-4 |q| |J e|)`, by `Graph.switch_logZ`. Valid for every real `q`,
real coupling and real vertex field. -/
theorem switch_acceptance (q : ℝ) (w : Wiring E M) (e : E) (i j : Fin M) :
    exp (-(4 * |q| * |J e|)) ≤
      min 1 (weight G J h q (Wiring.switch w e i j) / weight G J h q w) := by
  have hq := abs_nonneg q
  have hJ := abs_nonneg (J e)
  refine le_min (exp_le_one_iff.mpr (by nlinarith)) ?_
  rw [weight, weight, ← exp_sub, exp_le_exp, ← mul_sub]
  have hb := G.switch_logZ J w e i j h
  have := abs_mul q (log (G.coverZ J h (Wiring.switch w e i j)) - log (G.coverZ J h w))
  have h1 := neg_abs_le (q * (log (G.coverZ J h (Wiring.switch w e i j)) -
    log (G.coverZ J h w)))
  have h2 : |q| * |log (G.coverZ J h (Wiring.switch w e i j)) - log (G.coverZ J h w)| ≤
      |q| * (4 * |J e|) := mul_le_mul_of_nonneg_left hb (abs_nonneg q)
  nlinarith

/-- An off-diagonal transition of the switch chain is at least
the proposal probability times `exp (-4 |q| |J e|)` whenever it is a single
switch on `e`. -/
theorem switchChain_lower (q : ℝ) (w w' : {w // C w}) (hne : w' ≠ w) (e : E) (i j : Fin M)
    (hw : Wiring.switch w.val e i j = w'.val) :
    switchProposal C w w' * exp (-(4 * |q| * |J e|)) ≤ switchChain C G J h q w w' := by
  simp only [switchChain, metropolis, offDiag, hne, ite_false, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ ((switchProposal_proposal C).nonneg _ _)
  rw [← hw]
  exact switch_acceptance G J h q w.val e i j

end IsingGraphCovers.Chain
