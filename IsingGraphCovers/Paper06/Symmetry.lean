module

public import IsingGraphCovers.Paper06.Poisson
public import IsingGraphCovers.Paper03.LeeYang
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Multiset.Sort

/-! Finite-sample exchangeability for a prescribed (not necessarily palindromic)
edge schedule. The uniform product has one ordered distinct pair per occurrence,
indexed by edge and occurrence number, independently of the initial wiring. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVI
open Poisson

variable {E V : Type} [DecidableEq E] {M : ℕ}

abbrev RowPair (M : ℕ) := {p : Fin M × Fin M // p.1 ≠ p.2}
abbrev Draws (L : List E) (M : ℕ) := (e : E) → Fin (L.count e) → RowPair M
abbrev Sample (L : List E) (M : ℕ) := Wiring E M × Draws L M

def consume : List E → (E → List (RowPair M)) → List (E × Fin M × Fin M)
  | [], _ => []
  | e :: L, q =>
    match q e with
    | [] => []
    | p :: ps => (e, p.val) :: consume L (Function.update q e ps)

private theorem consume_spec (L : List E) (q : E → List (RowPair M))
    (hq : ∀ e, (q e).length = L.count e) :
    (consume L q).map Prod.fst = L ∧
    ∀ f, (consume L q).filter (fun s => s.1 = f) =
      (q f).map (fun p => (f, p.val)) := by
  induction L generalizing q with
  | nil =>
    refine ⟨rfl, fun f => ?_⟩
    have hf : q f = [] := List.eq_nil_of_length_eq_zero (by simpa using hq f)
    simp [consume, hf]
  | cons e L ih =>
    have he := hq e
    cases h : q e with
    | nil => simp [h] at he
    | cons p ps =>
      have ht : ∀ f, (Function.update q e ps f).length = L.count f := by
        intro f
        by_cases hf : f = e
        · subst f; simpa [h] using he
        · simpa [hf, List.count_cons_of_ne (Ne.symm hf)] using hq f
      obtain ⟨hm, hs⟩ := ih _ ht
      rw [consume, h]
      constructor
      · simp [hm]
      · intro f
        by_cases hf : e = f
        · subst f; simp [hs, h]
        · simp [hf, hs, Ne.symm hf]

variable (L : List E)

def steps (d : Draws L M) := consume L (fun e => List.ofFn (d e))

theorem steps_schedule (d : Draws L M) : (steps L d).map Prod.fst = L :=
  (consume_spec L (fun e => List.ofFn (d e)) (fun _ => List.length_ofFn)).1

theorem steps_on_edge (d : Draws L M) (f : E) :
    (steps L d).filter (fun s => s.1 = f) =
      (List.ofFn (d f)).map (fun p => (f, p.val)) :=
  (consume_spec L (fun e => List.ofFn (d e)) (fun _ => List.length_ofFn)).2 f

def flipDraws (d : Draws L M) : Draws L M := fun e i => d e i.rev

theorem flip_run (w : Wiring E M) (d : Draws L M) :
    switchSeq w (steps L (flipDraws L d)) = switchSeq w (steps L d).reverse := by
  apply switchSeq_regroup
  intro f
  rw [List.filter_reverse, steps_on_edge, steps_on_edge, ← List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [flipDraws, List.getElem_reverse, Fin.rev]
    apply congrArg (d f)
    apply Fin.ext
    dsimp
    omega

def after (x : Sample L M) := switchSeq x.1 (steps L x.2)

def turn (x : Sample L M) : Sample L M := (after L x, flipDraws L x.2)

theorem after_turn (x : Sample L M) : after L (turn L x) = x.1 := by
  change switchSeq (switchSeq x.1 (steps L x.2)) (steps L (flipDraws L x.2)) = _
  rw [flip_run, switchSeq_reverse]

theorem turn_twice : Function.Involutive (turn L (M := M)) := by
  intro x
  apply Prod.ext
  · exact after_turn L x
  · funext e i
    simp [turn, flipDraws]

variable [Fintype E]

open scoped Classical in
def prob (P : Sample L M → Prop) : ℝ :=
  (∑ x, if P x then (1 : ℝ) else 0) / Fintype.card (Sample L M)

theorem prob_one (hM : 2 ≤ M) : prob L (M := M) (fun _ => True) = 1 := by
  let p : RowPair M := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
    intro h; have := congrArg Fin.val h; simp at this⟩
  let : Nonempty (Sample L M) := ⟨(fun _ => 1, fun _ _ => p)⟩
  have h : (Fintype.card (Sample L M) : ℝ) ≠ 0 := by positivity
  simp only [prob, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self h]

/-- Equality of the two joint laws on all events. -/
theorem exchangeable (P : Wiring E M → Wiring E M → Prop) :
    prob L (fun x => P x.1 (after L x)) = prob L (fun x => P (after L x) x.1) := by
  classical
  unfold prob
  congr 1
  apply Fintype.sum_equiv (turn_twice L).toPerm
  intro x
  change (if P x.1 (after L x) then (1 : ℝ) else 0) =
    if P (after L (turn L x)) (after L x) then 1 else 0
  rw [after_turn]

def delta (F : Wiring E M → ℝ) (x : Sample L M) := F (after L x) - F x.1

theorem delta_symmetric (F : Wiring E M → ℝ) (P : ℝ → Prop) :
    prob L (fun x => P (delta L F x)) = prob L (fun x => P (-delta L F x)) := by
  simpa only [delta, neg_sub] using exchangeable L (fun w v => P (F v - F w))

theorem sign_law (hM : 2 ≤ M) (F : Wiring E M → ℝ) :
    prob L (fun x => 0 < delta L F x) = prob L (fun x => delta L F x < 0) ∧
    prob L (fun x => 0 < delta L F x) = (1 - prob L (fun x => delta L F x = 0)) / 2 := by
  have hs : prob L (fun x => 0 < delta L F x) = prob L (fun x => delta L F x < 0) := by
    simpa using delta_symmetric L F (fun t => 0 < t)
  refine ⟨hs, ?_⟩
  have ht : prob L (fun x => 0 < delta L F x) + prob L (fun x => delta L F x < 0) +
      prob L (fun x => delta L F x = 0) = 1 := by
    rw [← prob_one L hM]
    unfold prob
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rcases lt_trichotomy (delta L F x) 0 with h | h | h
    · simp [h, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  linarith

/-- Half the argument in [0,2π), with the cut at positive real activity. -/
def halfAngle (z : ℂ) : ℝ :=
  if z.arg < 0 then z.arg / 2 + Real.pi else z.arg / 2

variable [Fintype V] [DecidableEq V] (G : Graph V E) (J : E → ℝ)

def angles (w : Wiring E M) : List ℝ :=
  (((G.lift w).fieldZeros (fun a => J a.1)).map halfAngle).sort (· ≤ ·)

omit [DecidableEq E] in
theorem angles_multiset (w : Wiring E M) :
    (angles G J w : Multiset ℝ) =
      ((G.lift w).fieldZeros (fun a => J a.1)).map halfAngle :=
  Multiset.sort_eq _ _

omit [DecidableEq E] in
theorem angles_length (w : Wiring E M) :
    (angles G J w).length = Fintype.card V * M := by
  simp [angles, Multiset.length_sort, Graph.fieldZeros_card, Fintype.card_prod]

def ranked (j : Fin (Fintype.card V * M)) (w : Wiring E M) : ℝ :=
  (angles G J w).get (j.cast (angles_length G J w).symm)

theorem ranked_sign_law (hM : 2 ≤ M) (j : Fin (Fintype.card V * M)) :
    prob L (fun x => 0 < delta L (ranked G J j) x) =
      prob L (fun x => delta L (ranked G J j) x < 0) ∧
    prob L (fun x => 0 < delta L (ranked G J j) x) =
      (1 - prob L (fun x => delta L (ranked G J j) x = 0)) / 2 :=
  sign_law L hM _

end IsingGraphCovers.PaperVI
