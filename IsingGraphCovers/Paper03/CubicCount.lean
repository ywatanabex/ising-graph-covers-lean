module
public import IsingGraphCovers.Paper03.Cubic
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Counting exact uncoloured codes. Positions are auxiliary marks with
at most 104 choices per vertex. They suffice for a two-sided bound even
without a local decoder for the unmarked graph. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cubic
open Equiv Finset Frames
open scoped Classical
variable {m : ℕ}
abbrev Tuple (m : ℕ) := Wiring (Fin 2) m
abbrev Marked (m : ℕ) := SimpleGraph (Vertex m) × (Vertex m → Pos)
def plain (p : Perm (Vertex m)) (w : Tuple m) := (graph w).comap p.symm
def decorated (p : Perm (Vertex m)) (w : Tuple m) : Marked m :=
  (plain p w,fun z => (p.symm z).1)

theorem injective : Function.Injective (@graph m) := by
  intro w v e
  have left (u : Tuple m) (x : Fin m) : (graph u).Adj (49,x) (2,u 0 x) := ⟨2,rfl⟩
  have right (u : Tuple m) (x : Fin m) : (graph u).Adj (103,x) (3,u 1 x) := ⟨2,rfl⟩
  funext i
  apply Perm.ext
  intro x
  fin_cases i
  · have h := left w x
    rw [e] at h
    exact congrArg Prod.snd (unique v _ h (left v x) rfl)
  have h := right w x
  rw [e] at h
  exact congrArg Prod.snd (unique v _ h (right v x) rfl)

theorem plain_adj (p : Perm (Vertex m)) (w : Tuple m) (a b : Vertex m) :
    (plain p w).Adj (p a) (p b) ↔ (graph w).Adj a b := by simp [plain]

theorem layout_le {p q : Perm (Vertex m)} {w v : Tuple m}
    (e : decorated p w = decorated q v) : layout p ⊆ layout q := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  let f (u : Vertex m) := q.symm (p u)
  have col (u : Vertex m) : (f u).1 = u.1 := by
    have h := congrArg (fun a : Marked m => a.2 (p u)) e.symm
    simpa [decorated,f] using h
  have map {u t : Vertex m} (h : (graph w).Adj u t) : (graph v).Adj (f u) (f t) := by
    have h' := (plain_adj p w u t).mpr h
    rw [show plain p w = plain q v from congrArg Prod.fst e] at h'
    exact h'
  let y := (f (0,x)).2
  have step' (i : Pos) : f (i,x) = (i,y) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases hi : i = 0
      · subst i
        exact Prod.ext (col _) rfl
      obtain ⟨a,ha,hb⟩ := (table i).2.2 hi
      let j := (row i a).1
      have edge (u : Tuple m) (b : Fin m) : (graph u).Adj (i,b) (j,b) := by
        exact ⟨a,by simp [nextAt,hb,step,j]⟩
      have h := map (edge w x).symm
      rw [ih j ha] at h
      exact unique v _ h (edge v y).symm (col _)
  refine mem_image.mpr ⟨y,mem_univ _,funext fun i => ?_⟩
  exact (q.symm_apply_eq.mp (step' i)).symm

def read (a : Marked m) : Finset (Pos → Vertex m) :=
  if h : ∃ p w, decorated p w = a then layout h.choose else ∅

theorem recover (p : Perm (Vertex m)) (w : Tuple m) : read (decorated p w) = layout p := by
  have h : ∃ q v, decorated q v = decorated p w := ⟨p,w,rfl⟩
  rw [read,dite_eq_left h]
  obtain ⟨v,hv⟩ := h.choose_spec
  exact Subset.antisymm (layout_le hv) (layout_le hv.symm)

theorem reindex (p : Perm (Vertex m)) (σ : Perm (Fin m)) (w : Tuple m) :
    decorated (renumber p σ) w = decorated p (PairCode.conjugate σ w) := by
  apply Prod.ext _ (by funext x; rfl)
  change plain _ _ = plain _ _
  apply SimpleGraph.ext
  funext a b
  apply propext
  let g : Perm (Vertex m) := (Equiv.refl _).prodCongr σ
  obtain ⟨u,rfl⟩ := (renumber p σ).surjective a
  obtain ⟨v,rfl⟩ := (renumber p σ).surjective b
  rw [plain_adj]
  change _ ↔ (plain p _).Adj (p (g u)) (p (g v))
  rw [plain_adj]
  have e (i : Fin 3) :
      nextAt (PairCode.conjugate σ w) (g u) i = g (nextAt w u i) := by
    rcases u with ⟨j,x⟩
    simp only [nextAt,g,prodCongr_apply,Prod.map_apply,refl_apply]
    cases (row j i).2 <;> simp [step,PairCode.conjugate]
  change (∃ i, nextAt w u i = v) ↔ ∃ i, nextAt _ (g u) i = g v
  simp [e]

theorem marked_count (S : Finset (Tuple m))
    (h : ∀ σ w, w ∈ S → PairCode.conjugate σ w ∈ S) :
    (output decorated S).card * m.factorial = (104*m).factorial * S.card := by
  apply exact_output decorated S read recover
  · intro p w v e
    have h' : plain p w = plain p v := congrArg Prod.fst e
    apply injective
    apply SimpleGraph.ext
    funext a b
    apply propext
    rw [← plain_adj p,← plain_adj p,h']
  exact fun p σ w hw => ⟨_,h σ w hw,reindex p σ w⟩

set_option maxRecDepth 5000 in
/-- The exact-code count with explicit exponential loss on forgetting positions. -/
theorem count (S : Finset (Tuple m))
    (h : ∀ σ w, w ∈ S → PairCode.conjugate σ w ∈ S) :
    (output plain S).card * m.factorial ≤ (104*m).factorial * S.card ∧
    (104*m).factorial * S.card ≤ (output plain S).card * m.factorial * 104^(104*m) := by
  have eq : output plain S = (output decorated S).image Prod.fst := by
    ext z
    simp [output,decorated]
  rw [← marked_count S h]
  refine ⟨Nat.mul_le_mul_right _ (by rw [eq]; exact card_image_le),?_⟩
  have sub : output decorated S ⊆ output plain S ×ˢ (univ : Finset (Vertex m → Pos)) := by
    intro a ha
    exact mem_product.mpr ⟨by rw [eq]; exact mem_image_of_mem _ ha,mem_univ _⟩
  have b := card_le_card sub
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at b
  rw [mul_right_comm (output plain S).card]
  exact Nat.mul_le_mul_right _ b

end IsingGraphCovers.Cubic
