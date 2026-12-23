module
public import IsingGraphCovers.Paper03.Reading

/-! Joint fixed points and their recovery by subtraction on subsets. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Reading
open Equiv Faces Finset
open scoped Classical
variable {V E : Type} {n : ℕ} {G : Graph V E} [DecidableEq V] [Finite V]
    (T : RootedTree G) (w : Wiring E n)

def aligned := G.relabel w (fun v => ((T.potential w).val v)⁻¹)

def joint := {i : Fin n // ∀ e, ¬T.IsTreeEdge e → aligned T w e i = i}

theorem constant (s : V → Fin n) (h : sectionOn G (aligned T w) s) (v : V) :
    s v = s T.root := by
  suffices ∀ k, ∀ x, T.depth x ≤ k → s x = s T.root from this _ v le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [(T.depth_eq_zero x).mp (Nat.eq_zero_of_le_zero hx)]
  | succ k ih =>
    intro x hx
    by_cases e : x = T.root
    · rw [e]
    have q := h (T.edge x)
    rw [aligned,T.relabel_tree (T.potential_compatible w) ⟨x,e,rfl⟩,Perm.one_apply] at q
    rcases T.parent_edge x e with ⟨a,b⟩|⟨a,b⟩
    · rw [a] at q
      exact q.symm.trans (ih _ (by omega))
    rw [a] at q
    exact q.trans (ih _ (by omega))

omit [Finite V] [DecidableEq V] in
theorem section_relabel (g : V → Perm (Fin n)) (s : V → Fin n) :
    sectionOn G (G.relabel w g) (fun v => g v (s v)) ↔ sectionOn G w s := by
  simp only [sectionOn,Graph.relabel_step,Equiv.apply_eq_iff_eq]

omit [Finite V] [DecidableEq V] in
def relabelSections (g : V → Perm (Fin n)) :
    {s // sectionOn G w s} ≃ {s // sectionOn G (G.relabel w g) s} where
  toFun s := ⟨_,(section_relabel w g s.val).mpr s.property⟩
  invFun u := ⟨fun v => (g v).symm (u.val v), by
    rw [← section_relabel w g]
    simpa using u.property⟩
  left_inv s := by ext; simp
  right_inv s := by ext; simp

def fixedEquiv : {s // sectionOn G w s} ≃ joint T w :=
  (relabelSections w (fun v => ((T.potential w).val v)⁻¹)).trans
    { toFun := fun s => ⟨s.val T.root,fun e _ => by
        have h := s.property e
        rw [constant T w _ s.property,constant T w _ s.property (G.dst e)] at h
        exact h⟩
      invFun := fun i => ⟨fun _ => i.val,fun e => by
        change aligned T w e i.val = i.val
        by_cases h : T.IsTreeEdge e
        · have a : aligned T w e = 1 := T.relabel_tree (T.potential_compatible w) h
          exact congrArg (fun g : Perm (Fin n) => g i.val) a
        exact i.property e h⟩
      left_inv := fun s => Subtype.ext (funext fun v => (constant T w _ s.property v).symm)
      right_inv := fun _ => rfl }

theorem fixed_count : sections G w = Nat.card (joint T w) :=
  Nat.card_congr (fixedEquiv T w)

section Formula
variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A]

/-- Equation (4.2) in replica coordinates. In every connected spanning
subgraph the root constraint uses only the non-tree edges. -/
theorem coefficient_from_chords (G : Graph A D) [Nontrivial A] (w : Wiring D n) (b t : ℝ)
    (P : Polynomial ℝ) (h : ∀ q : ℕ, P.eval (q:ℝ) = replicated G w b t q) :
    ∃ N : Finset D → ℕ,
      (∀ F, (restrict G F).support.Connected →
        ∃ T : RootedTree (restrict G F), N F = Nat.card (joint T (fun e => w e.val))) ∧
      P.coeff 1 / n = b * ∑ F : Finset D with (restrict G F).support.Connected,
        t^F.card * (N F / (n:ℝ)) := by
  refine ⟨fun F => sections (restrict G F) (fun e => w e.val),?_,?_⟩
  · intro F hc
    obtain ⟨x,y,hxy⟩ := exists_pair_ne A
    have e := TreeGauge.nonempty_edge (restrict G F) hc hxy
    let T := TreeGauge.bfsTree (restrict G F) hc x
    exact ⟨T,fixed_count T _⟩
  rw [unique_interpolation G w b t P h]
  exact connected_coefficient G w b t

end Formula

section Inversion
variable {I : Type} [DecidableEq I] (σ : I → Perm (Fin n)) (a b : I → ℝ)

def flag (i : I) (x : Fin n) : ℝ := if σ i x = x then 1 else 0

def signal (K : Finset I) : ℝ :=
  ∑ x : Fin n, ∏ i ∈ K, (a i + b i * flag σ i x)

/-- A loop contributes the cut term a or the intact term b times its
fixed-point indicator. This inverts all subfamily measurements at once. -/
theorem decode (S : Finset I) (hb : ∀ i ∈ S, b i ≠ 0) :
    (#{x : Fin n | ∀ i ∈ S, σ i x = x} : ℝ) =
      (∑ K ∈ S.powerset, signal σ a b K * ∏ i ∈ S \ K, -a i) / ∏ i ∈ S, b i := by
  rw [eq_div_iff (prod_ne_zero_iff.mpr hb),← sum_boole,sum_mul]
  simp only [signal,sum_mul]
  rw [sum_comm (s := S.powerset)]
  apply sum_congr rfl
  intro x _
  rw [← prod_add]
  simp only [add_neg_cancel_comm,flag]
  rw [prod_mul_distrib,prod_boole,mul_comm]

end Inversion
end IsingGraphCovers.Reading
