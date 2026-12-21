module
public import IsingGraphCovers.Paper01.PressureRange

/-! The observable in A(b) counts sections of the projection. After alignment
each section corresponds to a single common fixed point of all chords. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set Ensemble
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m : ℕ}

/-- A choice of one sheet above every vertex, preserved on every edge. -/
def Sections (G : Graph V E) (w : Wiring E m) :=
  {s : V → Fin m // ∀ d, w d (s (G.src d)) = s (G.dst d)}

instance [Fintype V] [DecidableEq V] (w : Wiring E m) : Fintype (G.Sections w) :=
  by unfold Sections; infer_instance

def sectionsRelabel (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) :
    G.Sections w ≃ G.Sections (G.relabel w g) where
  toFun s := ⟨fun v => g v (s.val v),fun d => by rw [relabel_step,s.property]⟩
  invFun t := ⟨fun v => (g v).symm (t.val v), fun d => by
    rw [Equiv.eq_symm_apply]; exact t.property d⟩
  left_inv s := by apply Subtype.ext; funext v; simp
  right_inv s := by apply Subtype.ext; funext v; simp

variable [Fintype V] [DecidableEq V]
def sheetCount (G : Graph V E) (w : Wiring E m) := Fintype.card (G.Sections w)

def sheetFraction (G : Graph V E) (n : ℕ) (w : Wiring E (n+1)) :=
  (G.sheetCount w : ℝ) / size n

theorem sheet_relabel (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) :
    G.sheetCount (G.relabel w g) = G.sheetCount w :=
  Fintype.card_congr (sectionsRelabel w g).symm

variable [Fintype E] (T : RootedTree G)

theorem sheet_tuple (t : Wiring (Chord T) m) :
    G.sheetCount (liftTuple T t) = (fixed t).card := by
  have eq (s : G.Sections (liftTuple T t)) (k : ℕ) :
      ∀ v, T.depth v = k → s.val v = s.val T.root := by
    induction k with
    | zero =>
      intro v hv
      rw [(T.depth_eq_zero v).mp hv]
    | succ k ih =>
      intro v hv
      have hn : v ≠ T.root := fun he => by
        have := (T.depth_eq_zero v).mpr he
        omega
      have he := s.property (T.edge v)
      have ht : liftTuple T t (T.edge v) = 1 :=
        (T.alignedEquiv.symm t).property _ ⟨v,hn,rfl⟩
      rw [ht,Equiv.Perm.one_apply] at he
      rcases T.parent_edge v hn with ⟨a,b⟩|⟨a,b⟩
      · rw [a] at he
        exact he.symm.trans (ih _ (by omega))
      rw [a] at he
      exact he.trans (ih _ (by omega))
  rw [sheetCount,← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun s => ⟨s.val T.root, (mem_fixed ..).mpr fun d => ?_⟩,
    fun i => ⟨fun _ => i.val,fun d => ?_⟩,fun s => ?_,fun _ => rfl⟩
  · have step := s.property d.val
    rw [eq s _ _ rfl,eq s _ (G.dst d.val) rfl] at step
    simpa [liftTuple,RootedTree.alignedEquiv,d.property] using step
  · by_cases hd : T.IsTreeEdge d
    · simp [liftTuple,RootedTree.alignedEquiv,hd]
    simpa [liftTuple,RootedTree.alignedEquiv,hd] using
      (mem_fixed ..).mp i.property ⟨d,hd⟩
  apply Subtype.ext
  funext v
  exact (eq s _ _ rfl).symm

include T in
theorem fraction_mem (n : ℕ) (w : Wiring E (n+1)) :
    G.sheetFraction n w ∈ Icc (0:ℝ) 1 := by
  let eqv : Wiring E (n+1) ≃ Wiring (Chord T) (n+1) × T.Potential (n+1) :=
    T.alignEquiv.trans (T.alignedEquiv.prodCongr (Equiv.refl _))
  obtain ⟨⟨t,g⟩,rfl⟩ := eqv.symm.surjective w
  change G.sheetFraction n (G.relabel (liftTuple T t) g.val) ∈ _
  rw [sheetFraction,sheet_relabel,sheet_tuple]
  refine ⟨div_nonneg (by positivity) (size_pos n).le,(div_le_one (size_pos n)).mpr ?_⟩
  unfold size
  exact_mod_cast (show (fixed t).card ≤ n+1 by simpa using (fixed t).card_le_univ)

end IsingGraphCovers.Graph
