module
public import IsingGraphCovers.Paper01.Propagation
public import IsingGraphCovers.Paper01.CycleLift

/-! Circuits are minimal nonempty even edge sets. Follow the odd boundary
left after removing a marked edge to encode each circuit by a base word. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open CycleLift Hidden Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {S : Finset E}

def IsCircuit (G : Graph V E) (S : Finset E) :=
  S.Nonempty ∧ IsEven G S ∧ ∀ T ⊆ S, T.Nonempty → IsEven G T → S ⊆ T

def circuits [Fintype E] (G : Graph V E) :=
  univ.filter (IsCircuit G)

def Boundary (G : Graph V E) (S : Finset E) (x y : V) :=
  ∀ z, Even (degree G S z + (if x = z then 1 else 0) + if y = z then 1 else 0)

private theorem count_del {e : E} (he : e ∈ S) (p : E → Prop) [DecidablePred p] :
    (S.filter p).card = ((S.erase e).filter p).card + if p e then 1 else 0 := by
  rw [filter_erase]
  by_cases h : p e
  · rw [ite_eq_left h,card_erase_add_one (mem_filter.mpr ⟨he,h⟩)]
  · simp [h,erase_eq_of_notMem]

private theorem deg_del {e : E} (he : e ∈ S) (z : V) :
    degree G S z = degree G (S.erase e) z +
      (if G.src e = z then 1 else 0) + if G.dst e = z then 1 else 0 := by
  unfold degree
  rw [count_del he, count_del he (fun f => G.dst f = z)]
  omega

omit [DecidableEq E] in
private theorem incident {x y : V} (h : Boundary G S x y) (hn : x ≠ y) :
    ∃ a ∈ S, G.src a = x ∨ G.dst a = x := by
  by_contra! he
  have p : (S.filter fun e => G.src e = x) = ∅ := by
    ext e
    simp only [mem_filter,Finset.notMem_empty,iff_false]
    exact fun h => (he e h.1).1 h.2
  have q : (S.filter fun e => G.dst e = x) = ∅ := by
    ext e
    simp only [mem_filter,Finset.notMem_empty,iff_false]
    exact fun h => (he e h.1).2 h.2
  simpa [degree,p,q,hn.symm] using h x

variable {m : ℕ} (w : Wiring E m)

def trace : ∀ {R}, Fin m → Code E R → Inputs E m
  | 0, _, _ => ∅
  | r+1, i, c =>
    match c 0 with
    | none => ∅
    | some (e,true) => insert (e,i) (trace (R := r) (w e i) (Fin.tail c))
    | some (e,false) => insert (e,(w e).symm i) (trace (R := r) ((w e).symm i) (Fin.tail c))

variable {w} {x y : V × Fin m} {A : Inputs E m}

private theorem trail (R : ℕ) (ha : A.card ≤ R)
    (h : Boundary (G.lift w) A x y) :
    (∀ F, Disjoint F A → Route G w F R x y) ∧
    ∃ (c : Code E R) (T : Inputs E m), T ⊆ A ∧ IsEven (G.lift w) T ∧
      A = T ∪ trace w x.2 c := by
  induction R generalizing x A with
  | zero =>
    have ht : x = y := by
      by_contra hn
      obtain ⟨a,he,_⟩ := incident h hn
      have := card_pos.mpr (show A.Nonempty from ⟨a,he⟩)
      omega
    subst x
    have : A = ∅ := card_eq_zero.mp (by omega)
    subst A
    exact ⟨fun F _ => .stay,fun _ => none,∅,Finset.Subset.refl _,by simp [IsEven,degree],by simp [trace]⟩
  | succ R ih =>
    by_cases ht : x = y
    · subst x
      refine ⟨fun F _ => .stay, ?_⟩
      have he : IsEven (G.lift w) A := by
        intro z
        have hz := h z
        rw [Nat.even_iff] at hz ⊢
        omega
      refine ⟨fun _ => none,A,Finset.Subset.refl _,he,?_⟩
      simp [trace]
    obtain ⟨⟨e,i⟩,he,hu⟩ := incident h ht
    have sz := card_erase_add_one he
    rcases hu with hx|hx
    · subst x
      have hh : Boundary (G.lift w) (A.erase (e,i)) ((G.lift w).dst (e,i)) y := by
        intro z
        have hz := h z
        rw [deg_del he, Nat.even_iff] at hz
        rw [Nat.even_iff]
        omega
      obtain ⟨p,c,T,sub,ev,eq⟩ := ih (by omega) hh
      refine ⟨fun F d => .fwd (disjoint_right.mp d he) (p _ (d.mono_right
        (erase_subset ..))), Fin.cons (some (e,true)) c, T, sub.trans (erase_subset ..),ev,?_⟩
      simp only [Graph.lift,trace,Fin.cons_zero,Fin.tail_cons]
      simp only [Graph.lift] at eq
      rw [Finset.union_insert,← eq,insert_erase he]
    · subst x
      have hh : Boundary (G.lift w) (A.erase (e,i)) ((G.lift w).src (e,i)) y := by
        intro z
        have hz := h z
        rw [deg_del he, Nat.even_iff] at hz
        rw [Nat.even_iff]
        omega
      obtain ⟨p,c,T,sub,ev,eq⟩ := ih (by omega) hh
      refine ⟨fun F d => .bwd (disjoint_right.mp d he) (p _ (d.mono_right
        (erase_subset ..))), Fin.cons (some (e,false)) c, T, sub.trans (erase_subset ..),ev,?_⟩
      simp only [Graph.lift,trace,Fin.cons_zero,Fin.tail_cons, Equiv.symm_apply_apply]
      simp only [Graph.lift] at eq
      rw [Finset.union_insert,← eq,insert_erase he]

theorem encode (h : IsCircuit (G.lift w) A) (R : ℕ) (ha : A.card ≤ R)
    {a} (he : a ∈ A) :
    (∀ F, Disjoint F (A.erase a) → Route G w F R (G.src a.1,a.2) (G.dst a.1,w a.1 a.2)) ∧
    ∃ c : Code E R, A = insert a (trace w a.2 c) := by
  have h' : Boundary (G.lift w) (A.erase a) ((G.lift w).src a) ((G.lift w).dst a) := by
    intro z
    rw [← deg_del he]
    exact h.2.1 z
  obtain ⟨p,c,T,sub,ev,eq⟩ := trail R ((Finset.card_le_card (erase_subset ..)).trans ha) h'
  have ht : T = ∅ := by
    by_contra hn
    exact notMem_erase _ _ (sub (h.2.2 T (sub.trans (erase_subset ..))
      (Finset.ne_empty_iff_nonempty.mp hn) ev he))
  rw [ht,Finset.empty_union] at eq
  simp only [Graph.lift] at eq
  exact ⟨p,c,by rw [← eq,insert_erase he]⟩

theorem detours (h : IsCircuit (G.lift w) A) {R : ℕ} (ha : A.card ≤ R) :
    Detours G w R A := by
  refine ⟨h.1,fun a he F hf => (encode h R ha he).1 _ ?_⟩
  rw [Finset.disjoint_left]
  exact fun b hb he' => (mem_erase.mp he').1 (hf b hb (mem_erase.mp he').2)

variable [Fintype E]

theorem through (B : Finset (Inputs E m)) (a : E × Fin m) (R : ℕ)
    (h : ∀ C ∈ B, IsCircuit (G.lift w) C ∧ a ∈ C ∧ C.card ≤ R) :
    (B.card:ℝ) ≤ alphabet E ^ R := by
  choose c hc using fun C : ↥B => (encode (h _ C.property).1 R (h _ C.property).2.2
    (h _ C.property).2.1).2
  have inj : Function.Injective c := by
    intro u v he
    apply Subtype.ext
    rw [hc u,hc v,he]
  have bd := Fintype.card_le_of_injective c inj
  unfold Code at bd
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at bd
  unfold alphabet
  exact_mod_cast bd

end IsingGraphCovers.Circuit
