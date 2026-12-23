module

public import IsingGraphCovers.Paper06.Telescope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Basic

/-! Paper VI, §5. Diagonal `n` consists of `(i,j)=(a+1,n-a+1)`,
`0 ≤ a ≤ n`. Thus the long length is `N+3`, the short length `t+3`.
The graph-specific input is local: which word, if any, realizes each
prescribed prefix and suffix, and its weight. No analytic IBP estimate
or probabilistic bound on the original remainder is assumed proved here. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVI
open Finset Filter MeasureTheory
open scoped Topology

section Words
variable {K : Type*} [CommRing K]

def cutDiag (F : ℕ → ℕ → K) (n : ℕ) : K :=
  ∑ a ∈ range (n+1), F (a+1) (n-a+1)

def matchesEnds (P Q i j : ℕ) : Prop := i ≤ P ∧ j ≤ Q

instance (P Q i j : ℕ) : Decidable (matchesEnds P Q i j) := by
  unfold matchesEnds
  infer_instance

/-- Four choices of short ends, with the long ends fixed; short length `t+3`. -/
def endSign (P Q t : ℕ) : K :=
  (if P+Q < t+2 then 1 else 0) - (if P < t+2 then 1 else 0) -
    (if Q < t+2 then 1 else 0) + 1

private theorem countDiag (P Q n : ℕ) :
    cutDiag (fun i j => if matchesEnds P Q i j then (1 : K) else 0) n =
      ((min P (n+1) - (n+1-Q) : ℕ) : K) := by
  unfold cutDiag
  rw [← sum_filter]
  have he : (range (n+1)).filter (fun a => matchesEnds P Q (a+1) (n-a+1)) =
      Ico (n+1-Q) (min P (n+1)) := by
    refine Finset.ext fun a => ?_
    rw [Finset.mem_filter, mem_range, mem_Ico, matchesEnds]
    omega
  rw [he, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

/-- Equation (5.11), including empty rectangles and complete overlaps. -/
theorem endSign_eq (P Q t : ℕ) :
    endSign (K := K) P Q t =
      cutDiag (fun i j => if matchesEnds P Q i j then (1 : K) else 0) (t+1) -
      cutDiag (fun i j => if matchesEnds P Q i j then (1 : K) else 0) t := by
  rw [countDiag, countDiag]
  let x := min P (t+2) - (t+2-Q)
  let y := min P (t+1) - (t+1-Q)
  have h : x + (if P < t+2 then 1 else 0) + (if Q < t+2 then 1 else 0) =
      y + (if P+Q < t+2 then 1 else 0) + 1 := by
    unfold x y
    split_ifs <;> omega
  have hc := congrArg (Nat.cast (R := K)) h
  push_cast at hc
  change endSign P Q t = (x : K) - y
  unfold endSign
  linear_combination -hc

variable {W : Type*}

/-- A local splice certificate: an impossible splice or one matching word.
The uniqueness is only within the specified short length. -/
def Splice (S : Finset W) (P Q : W → ℕ) (b : W → K) (i j : ℕ) (z : K) : Prop :=
  (z = 0 ∧ ∀ v ∈ S, ¬ matchesEnds (P v) (Q v) i j) ∨
  ∃ v ∈ S, matchesEnds (P v) (Q v) i j ∧ b v = z ∧
    ∀ u ∈ S, matchesEnds (P u) (Q u) i j → u = v

private theorem splice_sum {S : Finset W} {P Q : W → ℕ} {b : W → K}
    {F : ℕ → ℕ → K} {n : ℕ}
    (h : ∀ i j, 1 ≤ i → 1 ≤ j → i+j = n+2 → Splice S P Q b i j (F i j)) :
    ∑ v ∈ S, cutDiag (fun i j => if matchesEnds (P v) (Q v) i j then (1 : K) else 0) n *
      b v = cutDiag F n := by
  unfold cutDiag
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  rcases h (a+1) (n-a+1) (by omega) (by omega) (by omega) with ⟨hz, hn⟩ | ⟨v,hv,hm,hb,hu⟩
  · rw [hz]
    exact sum_eq_zero fun u hu => by simp [hn u hu]
  · rw [sum_eq_single_of_mem v hv, ite_eq_left hm, one_mul, hb]
    intro u hmem hne
    rw [ite_eq_right (fun ht => hne (hu u hmem ht)), zero_mul]

/-- Equation (5.12). `R` tests edge overlap, `L` includes the two
missing half-edge factors at a vertex join. `h₂` excludes length two.
`hfull` gives the weight of each admissible cut of the original word. -/
theorem two_paths (N : ℕ) (S : ℕ → Finset W) (P Q : W → ℕ) (b : W → K)
    (U V : ℕ → K) (R L : ℕ → ℕ → K) (bw : K)
    (h₂ : R 1 1 = 0)
    (hover : ∀ t < N, ∀ i j, 1 ≤ i → 1 ≤ j → i+j = t+3 →
      Splice (S t) P Q b i j (U i * V j * R i j))
    (hjoin : ∀ t < N, ∀ i j, 1 ≤ i → 1 ≤ j → i+j = t+2 →
      Splice (S t) P Q b i j (U i * V j * L i j))
    (hfull : ∀ i j, 1 ≤ i → 1 ≤ j → i+j = N+2 → U i * V j * L i j = bw) :
    (∑ t ∈ range N, ∑ v ∈ S t, endSign (P v) (Q v) t * b v) =
      (∑ n ∈ range (N+1), cutDiag (fun i j => U i * V j * (R i j - L i j)) n) +
        ((N : K)+1) * bw := by
  let A := cutDiag (fun i j => U i * V j * R i j)
  let B := cutDiag (fun i j => U i * V j * L i j)
  have hs : ∀ t ∈ range N, (∑ v ∈ S t, endSign (P v) (Q v) t * b v) =
      A (t+1) - B t := by
    intro t ht
    rw [mem_range] at ht
    simp_rw [endSign_eq, sub_mul, sum_sub_distrib]
    exact congrArg₂ (· - ·) (splice_sum (hover t ht)) (splice_sum (hjoin t ht))
  have hA : A 0 = 0 := by simp [A, cutDiag, h₂]
  have hB : B N = ((N : K)+1) * bw := by
    change (∑ a ∈ range (N+1), U (a+1) * V (N-a+1) * L (a+1) (N-a+1)) = _
    trans ∑ _a ∈ range (N+1), bw
    · refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      exact hfull _ _ (by omega) (by omega) (by omega)
    simp
  have hd : ∀ n, cutDiag (fun i j => U i * V j * (R i j - L i j)) n = A n - B n := by
    intro n
    simp [A, B, cutDiag, mul_sub, sum_sub_distrib]
  rw [sum_congr rfl hs, sum_sub_distrib]
  simp_rw [hd]
  rw [sum_sub_distrib, sum_range_succ' A, hA, sum_range_succ B, hB]
  ring

end Words

open Telescope

/-- Scalar component of the transported row. `a k` is the arriving factor,
`d k` the departure factor of edge `k`. Apply also to the reversed path. -/
theorem cut_derivative {K : Type*} [NontriviallyNormedField K]
    (φ : ℕ → K → K) (z a d : ℕ → K)
    (hfix : ∀ k, φ k (z (k+1)) = z k)
    (hd : ∀ k, HasDerivAt (φ k) (a k * d (k+1)) (z (k+1))) (i : ℕ) :
    HasDerivAt (Psi φ (i+1))
      (a 0 * d (i+1) * ∏ k ∈ range i, (a (k+1) * d (k+1))) (z (i+1)) := by
  have hp : (∏ k ∈ range (i+1), a k * d (k+1)) =
      a 0 * d (i+1) * ∏ k ∈ range i, (a (k+1) * d (k+1)) := by
    rw [prod_mul_distrib, prod_range_succ' a, prod_range_succ, prod_mul_distrib]
    ring
  rw [← hp]
  exact hasDerivAt_Psi φ z _ hfix hd _

/-- The full diagonal in `two_paths` from actual half-edge products.
The right segment is indexed in forward order; `i` is the cut position,
`n = ℓ-1`, and edge zero is the closing edge. -/
theorem full_join {K : Type*} [CommRing K] (a d : ℕ → K) (i n : ℕ)
    (hi : 1 ≤ i) (hin : i < n) :
    (a 0 * d i * ∏ k ∈ Ico 1 i, a k * d k) *
      (d 0 * a (i+1) * ∏ k ∈ Ico (i+2) (n+1), a k * d k) *
      (a i * d (i+1)) = ∏ k ∈ range (n+1), a k * d k := by
  let g := fun k => a k * d k
  have he : (∏ k ∈ range (n+1), g k) =
      (∏ k ∈ range 1, g k) * ((∏ k ∈ Ico 1 (i+2), g k) *
        ∏ k ∈ Ico (i+2) (n+1), g k) := by
    rw [prod_Ico_consecutive g (by omega) (by omega),
      prod_range_mul_prod_Ico g (by omega)]
  change _ = ∏ k ∈ range (n+1), g k
  rw [he, prod_Ico_succ_top (by omega : 1 ≤ i+1), prod_Ico_succ_top hi, prod_range_one]
  unfold g
  ring

/-- Hessian contraction of the joined rows of `joined_eq_bilinear`,
with `T = R - L`. The base half-edges of distinct positions may agree. -/
theorem cut_entry {H : Type*} [Fintype H] [DecidableEq H] {K : Type*} [Field K]
    (I J : Finset ℕ) (d f : ℕ → H) (U V : Fin 2 × Fin 2 → ℕ → K)
    (T : Fin 2 × Fin 2 → H → H → K) (s : K) :
    (∑ x, ∑ y, ∑ c, (s * alpha c * ∑ i ∈ I.filter (fun i => d i = x),
      ∑ j ∈ J.filter (fun j => f j = y), U c i * V c j) * T c x y) =
    s * ∑ c, alpha c * ∑ i ∈ I, ∑ j ∈ J, U c i * V c j * T c (d i) (f j) := by
  rw [show (∑ x, ∑ y, ∑ c, (s * alpha c * ∑ i ∈ I.filter (fun i => d i = x),
      ∑ j ∈ J.filter (fun j => f j = y), U c i * V c j) * T c x y) =
      ∑ c, ∑ x, ∑ y, (s * alpha c * ∑ i ∈ I.filter (fun i => d i = x),
      ∑ j ∈ J.filter (fun j => f j = y), U c i * V c j) * T c x y from by
        rw [sum_comm (s := univ) (t := univ) (f := fun c x =>
          ∑ y, (s * alpha c * ∑ i ∈ I.filter (fun i => d i = x),
          ∑ j ∈ J.filter (fun j => f j = y), U c i * V c j) * T c x y)]
        exact sum_congr rfl fun _ _ => sum_comm, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, ← sum_fiberwise I d, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := I.filter _) (t := J), ← sum_fiberwise J f, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc, sum_mul, sum_comm (s := J.filter _) (t := I.filter _)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]

section Coefficients
variable {K : Type*} [Field K] [CharZero K]

def correction (b : K) := 2*b/(2+b)
def average (b : K) := 1+b/2

theorem correction_average (b : K) (hb : 2+b ≠ 0) :
    correction b * average b = b := by
  unfold correction average
  field_simp

theorem short_coefficient (b b' : K) (hb : 2+b ≠ 0) :
    correction b * average b * average b' = b + (1/2)*(b*b') := by
  rw [correction_average b hb, average]
  ring

theorem diagonal_cancel (b b' : K) (hb : 2+b ≠ 0) (hb' : 2+b' ≠ 0) :
    4*b*b' - 4*b*(correction b' * average b') - 4*(correction b * average b)*b' +
    4*(correction b * average b)*(correction b' * average b') = 0 := by
  rw [correction_average b hb, correction_average b' hb']
  ring

/-- `A` denotes the two-path sums, `D` the extended triangular cut sums.
The inputs are the two instances of `two_paths` (components 1 and 3). -/
theorem off_diagonal_cancel (N : ℕ) (M b b' A₁ A₃ D₁ D₃ : K)
    (h₁ : A₁ = D₁ + ((N : K)+1)*b)
    (h₃ : A₃ = D₃ + ((N : K)+1)*(b*b')) :
    -4/M^2 * correction b' * (D₁ + (1/2)*D₃) +
      4/M^2 * correction b' * (A₁ + (1/2)*A₃) =
      4/M^2 * correction b' * ((N : K)+1) * (b + (1/2)*(b*b')) := by
  rw [h₁, h₃]
  ring

end Coefficients

theorem cycle_weight (G b : ℝ) (hb : 0 < b) :
    G/(Real.exp (-Real.log b)+1) = G*b/(1+b) := by
  rw [Real.exp_neg, Real.exp_log hb]
  field_simp

/-- In fact the replacement error has a cubic numerator. -/
theorem cycle_error (G b : ℝ) (hb : 0 ≤ b) :
    G*b/(1+b) - 4*G*b/(2+b)^2 = G*b^3/((1+b)*(2+b)^2) := by
  field_simp
  ring

theorem cycle_error_bound (G b : ℝ) (hb : 0 ≤ b) (hG : 0 ≤ G) :
    |4*G*b/(2+b)^2 - G*b/(1+b)| ≤ G*b^2 := by
  rw [abs_sub_comm, cycle_error G b hb, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)]
  calc
    _ = G*b^2*b := by ring
    _ ≤ _ := by gcongr; nlinarith [pow_nonneg hb 3]

/-- Varying sample spaces, e.g. the lift and row choices at size `M`.
`q M = k(M)/M`; the hypothesis is precisely the eventual tail definition
of `E = O_P(q)`. The conclusion gives convergence in probability after
division by `h log(1/h)` with `h = 2q`. -/
theorem switch_scale {Ω : ℕ → Type*} [∀ M, MeasurableSpace (Ω M)]
    (μ : ∀ M, Measure (Ω M)) (E : ∀ M, Ω M → ℝ) (q : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hp : ∀ᶠ M in atTop, 0 < q M)
    (ht : ∀ δ : ENNReal, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in atTop, μ M {ω | C*q M < |E M ω|} ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun M => μ M {ω | ε < |E M ω / (2*q M * Real.log (1/(2*q M)))|})
      atTop (𝓝 0) := by
  have h : Tendsto (fun M => 2*q M) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using hq.const_mul 2, hp.mono fun M hM => mul_pos (by norm_num) hM⟩
  have hl : Tendsto (fun M => Real.log (1/(2*q M))) atTop atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun δ hδ => ?_⟩
  obtain ⟨δ', hd, hlt⟩ := exists_between hδ
  obtain ⟨C,hC,hbound⟩ := ht δ' hd
  filter_upwards [hp, hbound, hl.eventually (eventually_ge_atTop (C/ε))] with M hM hB hL
  refine lt_of_le_of_lt (le_trans (measure_mono ?_) hB) hlt
  intro ω hω
  have hlog : 0 < Real.log (1/(2*q M)) := lt_of_lt_of_le (by positivity : 0 < C/ε) hL
  change ε < |E M ω / (2*q M * Real.log (1/(2*q M)))| at hω
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*q M * Real.log (1/(2*q M))),
    lt_div_iff₀ (by positivity)] at hω
  change C*q M < |E M ω|
  apply lt_of_le_of_lt _ hω
  have hh := (div_le_iff₀ hε).mp hL
  nlinarith [mul_le_mul_of_nonneg_right hh hM.le, mul_pos hC hM]

end IsingGraphCovers.PaperVI
