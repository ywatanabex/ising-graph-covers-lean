module

public import IsingGraphCovers.Paper07.Core

/-! Paper VII: sign sectors of admissible real roots.

Adapted from `BPFixedPoints.Multigraph` (`mu_sub_mu`, `totalField_pos` and
`neg_iff_rev_neg`) in
`papers/graph-incidence-bp/bp-degree-syzygies-lean/BPFixedPoints/Real/SignSectors.lean`.
The Eulerian conclusion already follows from `BP.sector_eulerian`. -/

namespace IsingGraphCovers.PaperVII
open BP

variable {V E : Type}

/-- Split off the reverse dart without dividing by its message. -/
public theorem field_factor (G : Graph V E) [Fintype E] [DecidableEq V] [DecidableEq E]
    (b : V → ℝ) (y : Dart E → ℝ) (d : Dart E) :
    totalField G b y (tail G d) = cavity G b y d * y (rev d) := by
  have he : (Finset.univ.filter fun u => head G u = head G (rev d) ∧ u ≠ rev d) =
      (incoming G (tail G d)).erase (rev d) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_erase, incoming, Finset.mem_filter]
    simp [tail, and_comm]
  have hm : rev d ∈ incoming G (tail G d) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  unfold cavity
  rw [he, mul_assoc, Finset.prod_erase_mul _ _ hm]
  rfl

private theorem mu_sub_mu {A X Y p q : ℝ} (hX : X + A ≠ 0) (hY : Y + A ≠ 0)
    (hp : p * (X + A) = A * X + 1) (hq : q * (Y + A) = A * Y + 1) :
    Y * p / (1 + Y * p) ^ 2 - X * q / (1 + X * q) ^ 2 =
      A * (X - Y) * (X * Y - 1) / (A * X * Y + X + Y + A) ^ 2 := by
  have hp' := (eq_div_iff hX).2 hp
  have hq' := (eq_div_iff hY).2 hq
  have h1 : 1 + Y * p = (A * X * Y + X + Y + A) / (X + A) := by
    rw [hp']; field_simp; ring
  have h2 : 1 + X * q = (A * X * Y + X + Y + A) / (Y + A) := by
    rw [hq']; field_simp; ring
  rw [h1, h2, hp', hq']
  field_simp
  ring

section
variable {G : Graph V E} [Fintype E] [DecidableEq V] [DecidableEq E]
    {a : E → ℝ} {b : V → ℝ} {y : Dart E → ℝ}

private theorem msg_pos (ha : ∀ e, 0 < a e) (hy : Admissible G a b y)
    {d : Dart E} (h : 0 ≤ cavity G b y d) : 0 < y d := by
  apply pos_of_mul_pos_left _ (add_pos_of_nonneg_of_pos h (ha d.1)).le
  rw [hy.fixed]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (ha _).le h) one_pos

private theorem cavity_neg (ha : ∀ e, 0 < a e) (hy : Admissible G a b y)
    {d : Dart E} (h : y d < 0) : cavity G b y d < 0 :=
  lt_of_not_ge fun hn => h.not_ge (msg_pos ha hy hn).le

/-- A negative incoming message at a negative field leads to a strictly
smaller value of `F / (1 + F)²` among negative fields. -/
private theorem field_pos [Fintype V] (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v)
    (hy : Admissible G a b y) (i : V) : 0 < totalField G b y i := by
  set F := totalField G b y
  let μ := fun v => F v / (1 + F v) ^ 2
  by_contra hi
  have h0 : F i ≠ 0 := mul_ne_zero (hb i).ne' (Finset.prod_ne_zero_iff.mpr
    fun d _ => hy.nonzero d)
  have hineg := lt_of_le_of_ne (not_lt.mp hi) h0
  let N := Finset.univ.filter fun v => F v < 0
  obtain ⟨k, hk, hmin⟩ := N.exists_min_image μ ⟨i, by simp [N, hineg]⟩
  have hkneg : F k < 0 := (Finset.mem_filter.mp hk).2
  obtain ⟨d, hd, hpneg⟩ : ∃ d ∈ incoming G k, y d < 0 := by
    by_contra! hall
    exact hkneg.not_ge (mul_nonneg (hb k).le (Finset.prod_nonneg hall))
  have hhead : head G d = k := by simpa [incoming] using hd
  let X := cavity G b y d
  let Y := cavity G b y (rev d)
  let A := a d.1
  let j := tail G d
  have hX : X < 0 := cavity_neg ha hy hpneg
  have hFk : F k = Y * y d := by
    simpa only [tail_rev, rev_rev, hhead] using field_factor G b y (rev d)
  have hY : 0 < Y := by
    rw [hFk] at hkneg
    exact lt_of_not_ge fun hn => hkneg.not_ge (mul_nonneg_of_nonpos_of_nonpos hn hpneg.le)
  have hFj : F j = X * y (rev d) := field_factor G b y d
  have hjneg : F j < 0 := by
    rw [hFj]
    exact mul_neg_of_neg_of_pos hX (msg_pos ha hy hY.le)
  have hp : y d * (X + A) = A * X + 1 := hy.fixed d
  have hZ : A * X * Y + X + Y + A ≠ 0 := by
    have h1 : (1 + F k) * (X + A) = A * X * Y + X + Y + A := by
      rw [hFk]; linear_combination Y * hp
    rw [← h1]
    exact mul_ne_zero (hy.normal k) (hy.denom d)
  have hlt : μ j < μ k := by
    unfold μ
    rw [hFk, hFj, ← sub_pos, mu_sub_mu (hy.denom d) (hy.denom (rev d)) hp (hy.fixed (rev d))]
    exact div_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (ha _) (sub_neg.mpr (hX.trans hY)))
      (sub_neg.mpr ((mul_neg_of_neg_of_pos hX hY).trans zero_lt_one))) (sq_pos_of_ne_zero hZ)
  exact hlt.not_ge (hmin j (by simp [N, hjneg]))

end

/-- Positive parameters force equal signs on opposite darts and positive total fields. -/
public theorem signedRoots (G : Graph V E) [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {a : E → ℝ} {b : V → ℝ} (ha : ∀ e, 0 < a e) (hb : ∀ v, 0 < b v) :
    SignedRoots G a b := by
  intro y
  have hF := field_pos ha hb y.property
  refine ⟨?_, hF⟩
  have key (d : Dart E) (hd : y.val d < 0) : y.val (rev d) < 0 := by
    have h := hF (tail G d)
    rw [field_factor] at h
    exact lt_of_not_ge fun hn =>
      h.not_ge (mul_nonpos_of_nonpos_of_nonneg (cavity_neg ha y.property hd).le hn)
  exact fun e => ⟨key (e, false), key (e, true)⟩

end IsingGraphCovers.PaperVII
