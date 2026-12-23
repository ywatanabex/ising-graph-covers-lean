module

public import IsingGraphCovers.Paper08.Approximate
public import IsingGraphCovers.Paper08.Stabilize

/-! Restriction, orbit permutations and the joint cost in Proposition 5.8. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PaperVIII
open Approximate Stabilize Finset
open scoped Classical

variable {S X Y : Type}

abbrev Tuple (S X : Type) := S → Equiv.Perm X
abbrev Relations (S : Type) := List (List (S × Bool))

def common (B : Tuple S X) (x : X) := ∀ s, B s x = x

def failures (B : Tuple S X) (x : X) (R : Relations S) : ℕ :=
  (R.map fun w => if evalWord B w x = x then 0 else 1).sum

def charge (R : Relations S) (B : Tuple S X) (x : X) :=
  failures B x R + if common B x then 1 else 0

def H [Fintype X] (R : Relations S) (B : Tuple S X) := ∑ x, charge R B x
def D [Fintype X] (R : Relations S) (B : Tuple S X) := ∑ x, failures B x R
def f [Fintype X] (B : Tuple S X) := (univ.filter (common B)).card
def fixed [Fintype X] (P : Equiv.Perm X) := (univ.filter fun x => P x = x).card

theorem H_eq [Fintype X] (R : Relations S) (B : Tuple S X) :
    H R B = D R B + f B := by
  simp only [H, charge, D, f, sum_add_distrib, card_filter]

theorem D_eq [Fintype X] [DecidableEq X] (R : Relations S) (B : Tuple S X) :
    D R B = (R.map (viol B)).sum := by
  induction R with
  | nil => simp [D, failures]
  | cons w R ih =>
    simp only [D, failures, List.map_cons, List.sum_cons, sum_add_distrib] at *
    rw [ih, viol, hdist, card_filter]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases he : evalWord B w x = x <;> simp [he]

/-- The finite-action hypothesis on the presentation. -/
def TrivialFinite (R : Relations S) : Prop :=
  ∀ {X : Type} [Fintype X] (B : Tuple S X),
    (∀ w ∈ R, ∀ x, evalWord B w x = x) → ∀ x, common B x

theorem eval_map {B : Tuple S X} {C : Tuple S Y} (g : X → Y)
    (e : ∀ s x, g (B s x) = C s (g x)) (w : List (S × Bool)) (x : X) :
    g (evalWord B w x) = evalWord C w (g x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨s,b⟩ := a
    simp only [evalWord, Equiv.Perm.mul_apply, ih]
    congr 1
    split
    · apply (C s).injective
      rw [← e]
      simp
    · exact e s x

theorem common_eval {B : Tuple S X} {x : X} (h : common B x) (w : List (S × Bool)) :
    evalWord B w x = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [evalWord, Equiv.Perm.mul_apply]
    split
    · have hi : (B a.1)⁻¹ x = x := by
        apply (B a.1).injective
        simp [h a.1]
      rw [hi, ih]
    · rw [h, ih]

theorem zero_failures {B : Tuple S X} {x : X} {R : Relations S} :
    failures B x R = 0 ↔ ∀ w ∈ R, evalWord B w x = x := by
  induction R with
  | nil => simp [failures]
  | cons w R ih =>
    simp only [failures, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at *
    simp [ih]

theorem failures_le {B : Tuple S X} {C : Tuple S Y} {x : X} {y : Y}
    (h : ∀ w, evalWord B w x = x → evalWord C w y = y) (R : Relations S) :
    failures C y R ≤ failures B x R := by
  induction R with
  | nil => exact le_rfl
  | cons w R ih =>
    simp only [failures, List.map_cons, List.sum_cons] at *
    apply Nat.add_le_add _ ih
    split_ifs <;> first | omega | exact False.elim (by solve_by_elim)

def restrict (B : Tuple S X) (p : X → Prop) (hp : ∀ s x, p (B s x) ↔ p x) :
    Tuple S (Subtype p) := fun s => (B s).subtypePerm (hp s)

theorem restrict_eval (B : Tuple S X) (p : X → Prop) (hp : ∀ s x, p (B s x) ↔ p x)
    (w : List (S × Bool)) (x : Subtype p) :
    evalWord (restrict B p hp) w x = x ↔ evalWord B w x.val = x.val := by
  rw [← Subtype.val_inj, eval_map (B := restrict B p hp) (C := B) Subtype.val
    (fun _ _ => rfl)]

theorem restrict_charge (R : Relations S) (B : Tuple S X) (p : X → Prop)
    (hp : ∀ s x, p (B s x) ↔ p x) (x : Subtype p) :
    charge R (restrict B p hp) x = charge R B x := by
  have he : common (restrict B p hp) x ↔ common B x :=
    forall_congr' fun _ => Subtype.val_inj.symm
  simp only [charge, failures, restrict_eval, he]

section Orbits

variable {K : Type} [Group K] [MulAction K X]
  {B : Tuple S X} (hB : ∀ s, Commutes (K := K) (B s))

theorem inv_comm {P : Equiv.Perm X} (h : Commutes (K := K) P) :
    Commutes (K := K) P⁻¹ := by
  intro a x
  apply P.injective
  rw [h]
  simp

def quotientTuple : Tuple S (Orbits K X) := fun s =>
  { toFun := induced (hB s)
    invFun := induced (inv_comm (hB s))
    left_inv := by
      intro o
      induction o using Quotient.inductionOn
      simp
    right_inv := by
      intro o
      induction o using Quotient.inductionOn
      simp }

theorem preservesFree (s : S) (o : Orbits K X) :
    FreeOrbit (quotientTuple hB s o) ↔ FreeOrbit o := by
  refine ⟨fun h => ?_, induced_free (hB s)⟩
  have he : FreeOrbit ((quotientTuple hB s)⁻¹ (quotientTuple hB s o)) :=
    induced_free (inv_comm (hB s)) h
  simpa using he

def freeTuple := restrict (quotientTuple hB) FreeOrbit (preservesFree hB)
def otherTuple := restrict (quotientTuple hB) (fun o => ¬ FreeOrbit o)
  (fun s o => not_congr (preservesFree hB s o))

abbrev proj (K : Type) [Group K] [MulAction K X] (x : X) : Orbits K X :=
  Quotient.mk'' x

variable {R : Relations S}

theorem charge_le [Fintype X] (hR : TrivialFinite R) (x : X) :
    charge R (quotientTuple hB) (proj K x) ≤ charge R B x := by
  have step (w) : evalWord B w x = x →
      evalWord (quotientTuple hB) w (proj K x) = proj K x := by
    rw [← eval_map (B := B) (C := quotientTuple hB) (proj K) (fun _ _ => rfl)]
    exact fun h => congrArg (proj K) h
  have hd := failures_le step R
  unfold charge
  split
  · rename_i hc
    let p := fun y => proj K y = proj K x
    have hp (s : S) (y : X) : p (B s y) ↔ p y := by
      change quotientTuple hB s (proj K y) = proj K x ↔ _
      conv => lhs; rhs; rw [← hc s]
      exact (quotientTuple hB s).injective.eq_iff
    have hq : failures (quotientTuple hB) (proj K x) R = 0 := by
      apply zero_failures.mpr
      intro w _
      exact common_eval hc w
    by_cases hz : failures B x R = 0
    · have ht := hR (restrict B p hp) (by
        intro w hw y
        apply (restrict_eval ..).mpr
        obtain ⟨a, ha⟩ := orbit_mk_eq.mp y.property
        rw [← ha, ← eval_map (B := B) (C := B) (fun z => a • z)
          (fun s z => (hB s a z).symm), zero_failures.mp hz w hw])
      have hx : common B x := fun s =>
        congrArg Subtype.val (ht ⟨x,rfl⟩ s)
      rw [ite_eq_left hx]
      omega
    · omega
  · omega

variable [Fintype K] [Fintype X]

/-- Each orbit pays its charge at every point of the fibre. -/
theorem compression (hR : TrivialFinite R) :
    Fintype.card K * H R (freeTuple hB) + H R (otherTuple hB) ≤ H R B := by
  let c := charge R (quotientTuple hB)
  have aux (o : Orbits K X) :
      (if FreeOrbit o then Fintype.card K else 1) * c o ≤
       ∑ x : X with proj K x = o, charge R B x := by
    obtain ⟨x,rfl⟩ := Quotient.mk''_surjective o
    let u := univ.filter fun y : X => proj K y = proj K x
    have hw : (if FreeOrbit (proj K x) then Fintype.card K else 1) ≤ u.card := by
      split
      · exact (card_free_fiber (freeOrbit_mk.mp ‹_›)).ge
      · exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    apply le_trans (Nat.mul_le_mul_right (c (proj K x)) hw)
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have he := (mem_filter.mp hy).2
    change c (proj K x) ≤ _
    rw [← he]
    exact charge_le hB hR y
  have ha := sum_le_sum (s := univ) fun o _ => aux o
  rw [sum_fiberwise] at ha
  rw [← Fintype.sum_subtype_add_sum_subtype FreeOrbit] at ha
  have hn (o : {o : Orbits K X // ¬ FreeOrbit o}) : ¬ FreeOrbit o.val := o.property
  simp only [Subtype.property, ite_true, hn, ite_false, one_mul,
    ← mul_sum] at ha
  unfold H freeTuple otherTuple
  simp only [restrict_charge]
  exact ha

end Orbits
end IsingGraphCovers.PaperVIII
