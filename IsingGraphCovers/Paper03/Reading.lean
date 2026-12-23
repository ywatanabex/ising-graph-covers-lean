module
public import IsingGraphCovers.Paper01.Pieces
public import IsingGraphCovers.Common.TreeGauge
public import Mathlib.Algebra.Polynomial.Roots

/-! Part III (4.2). Extract the linear term in the number q of replicas.
Each base vertex chooses one sheet and one of q copies. Edges contribute
an interaction precisely when both choices agree across the lifted edge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Reading
open Finset Polynomial Faces
open scoped Classical
variable {V E : Type} {n : ℕ} (G : Graph V E)

def restrict (F : Finset E) : Graph V F where
  src e := G.src e.val
  dst e := G.dst e.val
  loopless e := G.loopless e.val

def sectionOn (w : Wiring E n) (s : V → Fin n) : Prop :=
  ∀ e, w e (s (G.src e)) = s (G.dst e)

def sections (w : Wiring E n) := Nat.card {s // sectionOn G w s}

def mono (q : ℕ) := {c : V → Fin q // ∀ e, c (G.src e) = c (G.dst e)}

def paint (q : ℕ) : mono G q ≃ (G.support.ConnectedComponent → Fin q) where
  toFun c := SimpleGraph.ConnectedComponent.lift c.val
    (fun _ _ p _ => Piece.along G c.val c.property ⟨p⟩)
  invFun f := ⟨fun v => f (G.support.connectedComponentMk v),
    fun e => congrArg f (Piece.dst G e).symm⟩
  left_inv _ := rfl
  right_inv f := by
    funext x
    induction x using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

theorem colour_count (q : ℕ) [Fintype V] :
    Nat.card (mono G q) = q ^ G.components := by
  rw [Nat.card_congr (paint G q),Nat.card_fun,Nat.card_fin]
  rfl

variable [Fintype V] [Fintype E] (w : Wiring E n)

/-- Vertex prefactor b and edge excess t can be chosen independently. -/
def replicated (b t : ℝ) (q : ℕ) : ℝ :=
  b * ∑ s : V → Fin n, ∑ c : V → Fin q, ∏ e : E,
    (1 + if w e (s (G.src e)) = s (G.dst e) ∧ c (G.src e) = c (G.dst e) then t else 0)

def counting (b t : ℝ) : ℝ[X] :=
  C b * ∑ F : Finset E, C (t^F.card * sections (restrict G F) (fun e => w e.val)) *
    X ^ (restrict G F).components

omit [Fintype E] in
private theorem each (F : Finset E) (t : ℝ) (q : ℕ) :
    (∑ s : V → Fin n, ∑ c : V → Fin q, ∏ e ∈ F,
      (if w e (s (G.src e)) = s (G.dst e) ∧ c (G.src e) = c (G.dst e) then t else 0)) =
    t^F.card * sections (restrict G F) (fun e => w e.val) * (q:ℝ)^(restrict G F).components := by
  let A (s : V → Fin n) := ∀ e : F, w e.val (s (G.src e.val)) = s (G.dst e.val)
  let B (c : V → Fin q) := ∀ e : F, c (G.src e.val) = c (G.dst e.val)
  have eq (s : V → Fin n) (c : V → Fin q) :
      (∏ e ∈ F, (if w e (s (G.src e)) = s (G.dst e) ∧ c (G.src e) = c (G.dst e)
        then t else 0)) =
      (t^F.card * (if A s then (1:ℝ) else 0)) * (if B c then (1:ℝ) else 0) := by
    rw [prod_ite_zero,prod_const]
    have h : (∀ e ∈ F, w e (s (G.src e)) = s (G.dst e) ∧ c (G.src e) = c (G.dst e)) ↔
        A s ∧ B c := by simp [A,B,Subtype.forall,forall_and]
    by_cases a : A s <;> by_cases b : B c <;> simp [h,a,b]
  simp_rw [eq,← mul_sum,← sum_mul]
  rw [← mul_sum,sum_boole,sum_boole]
  have ca : #{s | A s} = sections (restrict G F) (fun e => w e.val) := by
    change _ = Nat.card {s // A s}
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have cb : #{c | B c} = q ^ (restrict G F).components := by
    rw [← colour_count]
    change _ = Nat.card {c // B c}
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [ca,cb,Nat.cast_pow]

theorem interpolation (b t : ℝ) (q : ℕ) :
    (counting G w b t).eval (q:ℝ) = replicated G w b t q := by
  simp only [counting,eval_mul,eval_C,eval_finsetSum,eval_pow,eval_X,replicated,
    prod_one_add,powerset_univ]
  congr 1
  simp_rw [← each]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem unique_interpolation (b t : ℝ) (P : ℝ[X])
    (h : ∀ q : ℕ, P.eval (q:ℝ) = replicated G w b t q) : P = counting G w b t := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  rintro _ ⟨q,rfl⟩
  exact (h q).trans (interpolation G w b t q).symm

omit [Fintype V] in
theorem connected_coefficient (b t : ℝ) :
    (counting G w b t).coeff 1 / n =
    b * ∑ F : Finset E with (restrict G F).support.Connected,
      t^F.card * (sections (restrict G F) (fun e => w e.val) / (n:ℝ)) := by
  rw [counting,coeff_C_mul,finsetSum_coeff,mul_div_assoc,sum_div,sum_filter]
  congr 1
  apply sum_congr rfl
  intro F _
  rw [coeff_C_mul,coeff_X_pow]
  have h : 1 = (restrict G F).components ↔ (restrict G F).support.Connected :=
    eq_comm.trans SimpleGraph.card_connectedComponent_eq_one_iff
  by_cases a : (restrict G F).support.Connected <;> simp [h,a,mul_div_assoc]

end IsingGraphCovers.Reading
