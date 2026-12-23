module

public import IsingGraphCovers.Common.Graph

/-! Paper VI, §5.4, (5.13) and Proposition 5.12. Finite combinatorics of switches.

A step is a triple `(e, i, j)`: switch the rows `i, j` of the base edge `e`
(`Wiring.switch`). `switchSeq w L` performs the steps of the list `L` in order.

* `switchSeq_apply`: `(switchSeq w L) f = w f * swapProd f L`, where
  `swapProd f L` is the ordered product of the transpositions of the steps of
  `L` on the edge `f`. Hence (`switchSeq_regroup`) the result depends only on
  the per-edge sublists `L.filter (·.1 = f)`: "switches on different base edges
  commute, so the steps can be regrouped edge by edge using the same row pairs;
  the initial and final lifts are unchanged". `switch_comm` is the two-step
  case.
* `switchSeq_append`, `switchSeq_reverse`: running the reversed list undoes
  the steps; `switchSeqEquiv L` is a bijection of wirings.
* `card_switchSeq_fiber`, `uniform_after_switches`: for every fixed list of
  row pairs, and for any random list independent of the lift, a uniform
  initial wiring gives a uniform final wiring ("conditional on the entire list
  of row pairs the final lift is uniform"; "a switch at uniformly chosen rows
  preserves the uniform law").
* `lift_switch_src`, `lift_switch_dst`, `card_changed_le_two`: one switch
  changes the targets of at most the two lifted edges `(e,i)`, `(e,j)`.
* `card_hits_le`, `hit_prob_le`: given the lift and one chosen row `i`, the
  number of other rows `j ≠ i` whose old edge `(e,j)` meets a given vertex set
  `C` (e.g. the vertices of a cycle of length `ℓ`, `|C| ≤ ℓ`) is at most
  `2|C|`, so the uniform other row meets it with probability at most
  `2ℓ/(M-1)`.

Not formalized: the moment estimates, the Poisson (Stein) approximation and
the martingale argument themselves. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Poisson
open Finset

variable {V E : Type} [DecidableEq E] {M : ℕ}

/-- Perform the steps of a list in order. -/
def switchSeq (w : Wiring E M) : List (E × Fin M × Fin M) → Wiring E M
  | [] => w
  | s :: L => switchSeq (Wiring.switch w s.1 s.2.1 s.2.2) L

/-- Ordered product of the transpositions of the steps on the edge `f`. -/
def swapProd (f : E) : List (E × Fin M × Fin M) → Equiv.Perm (Fin M)
  | [] => 1
  | s :: L => (if s.1 = f then Equiv.swap s.2.1 s.2.2 else 1) * swapProd f L

theorem switchSeq_apply (w : Wiring E M) (L : List (E × Fin M × Fin M)) (f : E) :
    switchSeq w L f = w f * swapProd f L := by
  induction L generalizing w with
  | nil => simp [switchSeq, swapProd]
  | cons s L ih =>
    simp only [switchSeq, swapProd, ih]
    by_cases h : s.1 = f
    · subst h; simp [Wiring.switch, mul_assoc]
    · simp [Wiring.switch, Ne.symm h, h]

theorem swapProd_filter (f : E) (L : List (E × Fin M × Fin M)) :
    swapProd f (L.filter fun s => s.1 = f) = swapProd f L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    by_cases h : s.1 = f
    · simp [h, swapProd, ih]
    · simp [h, swapProd, ih]

/-- **Regrouping.** If two lists have the same steps on every base edge, in the
same order, they give the same final wiring. -/
theorem switchSeq_regroup (w : Wiring E M) {L L' : List (E × Fin M × Fin M)}
    (h : ∀ f, L.filter (fun s => s.1 = f) = L'.filter (fun s => s.1 = f)) :
    switchSeq w L = switchSeq w L' := by
  funext f
  rw [switchSeq_apply, switchSeq_apply, ← swapProd_filter f L, h f, swapProd_filter]

/-- Switches on different base edges commute. -/
theorem switch_comm (w : Wiring E M) {e f : E} (hef : e ≠ f) (i j k l : Fin M) :
    Wiring.switch (Wiring.switch w e i j) f k l = Wiring.switch (Wiring.switch w f k l) e i j := by
  funext g
  by_cases he : g = e
  · subst he; simp [Wiring.switch, hef]
  · by_cases hf : g = f
    · subst hf; simp [Wiring.switch, he]
    · simp [Wiring.switch, he, hf]

theorem switchSeq_append (w : Wiring E M) (L L' : List (E × Fin M × Fin M)) :
    switchSeq w (L ++ L') = switchSeq (switchSeq w L) L' := by
  induction L generalizing w with
  | nil => rfl
  | cons s L ih => exact ih _

/-- Running the reversed list undoes the steps. -/
theorem switchSeq_reverse (w : Wiring E M) (L : List (E × Fin M × Fin M)) :
    switchSeq (switchSeq w L) L.reverse = w := by
  induction L generalizing w with
  | nil => rfl
  | cons s L ih =>
    rw [List.reverse_cons, switchSeq_append]
    simp only [switchSeq]
    rw [ih]
    exact Wiring.switch_twice _ _ _ _

/-- A fixed list of steps acts bijectively on wirings. -/
def switchSeqEquiv (L : List (E × Fin M × Fin M)) : Wiring E M ≃ Wiring E M where
  toFun w := switchSeq w L
  invFun w := switchSeq w L.reverse
  left_inv w := switchSeq_reverse w L
  right_inv w := by
    have := switchSeq_reverse w L.reverse
    rwa [List.reverse_reverse] at this

variable [Fintype E]

/-- Every final wiring has exactly one preimage under a fixed list of steps;
so a uniform initial wiring gives a uniform final wiring. -/
theorem card_switchSeq_fiber (L : List (E × Fin M × Fin M)) (w' : Wiring E M) :
    (univ.filter fun w : Wiring E M => switchSeq w L = w').card = 1 := by
  rw [card_eq_one]
  refine ⟨switchSeq w' L.reverse, ?_⟩
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro rfl; exact (switchSeq_reverse w L).symm
  · rintro rfl
    have := switchSeq_reverse w' L.reverse
    rwa [List.reverse_reverse] at this

/-- **Uniformity is preserved by random switches independent of the lift.**
For any finite family of step lists `L ι` with weights `q ι` (the law of the
row pairs), the uniform initial wiring and independent choice of the list give
the final wiring `w'` with probability `(∑ q)/|Wiring|`, for every `w'`. -/
theorem uniform_after_switches {ι : Type*} [Fintype ι] (L : ι → List (E × Fin M × Fin M))
    (q : ι → ℝ) (w' : Wiring E M) :
    ∑ x : ι, ∑ w : Wiring E M, q x / Fintype.card (Wiring E M) *
        (if switchSeq w (L x) = w' then 1 else 0)
      = (∑ x, q x) / Fintype.card (Wiring E M) := by
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, sum_const, card_switchSeq_fiber, one_smul]

/-! ### One switch changes at most two lifted edges -/

variable (G : Graph V E)

omit [Fintype E] in
theorem lift_switch_src (w : Wiring E M) (e : E) (i j : Fin M) (p : E × Fin M) :
    (G.lift (Wiring.switch w e i j)).src p = (G.lift w).src p := rfl

omit [Fintype E] in
theorem lift_switch_dst (w : Wiring E M) (e : E) (i j : Fin M) (p : E × Fin M)
    (hp : p ≠ (e, i) ∧ p ≠ (e, j)) :
    (G.lift (Wiring.switch w e i j)).dst p = (G.lift w).dst p := by
  obtain ⟨f, a⟩ := p
  simp only [Graph.lift, Prod.mk.injEq, true_and]
  by_cases hf : f = e
  · subst hf
    have hi : a ≠ i := fun h => hp.1 (by rw [h])
    have hj : a ≠ j := fun h => hp.2 (by rw [h])
    simp [Wiring.switch, Equiv.swap_apply_of_ne_of_ne hi hj]
  · simp [Wiring.switch, hf]

/-- One switch changes the targets of at most two lifted edges. -/
theorem card_changed_le_two [DecidableEq V] (w : Wiring E M) (e : E) (i j : Fin M) :
    (univ.filter fun p : E × Fin M =>
      (G.lift (Wiring.switch w e i j)).dst p ≠ (G.lift w).dst p).card ≤ 2 := by
  calc _ ≤ ({(e, i), (e, j)} : Finset (E × Fin M)).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp only [mem_insert, mem_singleton]
        by_contra h
        push Not at h
        exact hp (lift_switch_dst G w e i j p h)
    _ ≤ 2 := card_le_two

/-! ### Hitting a given cycle with the other row -/

omit [Fintype E] [DecidableEq E] in
/-- Given the lift and the first row `i`, at most `2|C|` other rows `j` have an
old edge `(e,j)` with an endpoint in `C`. -/
theorem card_hits_le [DecidableEq V] (w : Wiring E M) (e : E) (i : Fin M)
    (C : Finset (V × Fin M)) :
    ((univ.erase i).filter fun j : Fin M =>
      (G.src e, j) ∈ C ∨ (G.dst e, w e j) ∈ C).card ≤ 2 * C.card := by
  have h1 : (univ.filter fun j : Fin M => (G.src e, j) ∈ C).card ≤ C.card :=
    card_le_card_of_injOn (fun j => (G.src e, j)) (fun j hj => (mem_filter.1 hj).2)
      (fun a _ b _ h => (Prod.mk.inj h).2)
  have h2 : (univ.filter fun j : Fin M => (G.dst e, w e j) ∈ C).card ≤ C.card :=
    card_le_card_of_injOn (fun j => (G.dst e, w e j)) (fun j hj => (mem_filter.1 hj).2)
      (fun a _ b _ h => (w e).injective (Prod.mk.inj h).2)
  calc _ ≤ ((univ.filter fun j : Fin M => (G.src e, j) ∈ C) ∪
          (univ.filter fun j : Fin M => (G.dst e, w e j) ∈ C)).card := by
        apply card_le_card
        intro j hj
        simp only [mem_filter, mem_erase, mem_univ, and_true, mem_union, true_and] at hj ⊢
        exact hj.2
    _ ≤ _ := (card_union_le _ _).trans (by omega)

omit [Fintype E] [DecidableEq E] in
/-- The uniform other row `j ≠ i` meets a given set of at most `ℓ` lifted
vertices with probability at most `2ℓ/(M-1)`. -/
theorem hit_prob_le [DecidableEq V] (w : Wiring E M) (e : E) (i : Fin M)
    (C : Finset (V × Fin M)) {ℓ : ℕ} (hC : C.card ≤ ℓ) (hM : 2 ≤ M) :
    ((((univ.erase i).filter fun j : Fin M =>
      (G.src e, j) ∈ C ∨ (G.dst e, w e j) ∈ C).card : ℝ) / (univ.erase i).card)
      ≤ 2 * ℓ / (M - 1) := by
  have hcard : ((univ.erase i).card : ℝ) = M - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    simp
  rw [hcard]
  have hpos : (0 : ℝ) < M - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  apply div_le_div_of_nonneg_right _ hpos.le
  have := card_hits_le G w e i C
  have h' : (2 * C.card : ℕ) ≤ 2 * ℓ := by omega
  exact_mod_cast this.trans h'

end IsingGraphCovers.Poisson
