module
public import IsingGraphCovers.Paper01.FixedSheets

/-! The one-sheet splitting identity for the actual finite spin sum, including m = 0. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Residual
open Real Filter Set Ensemble
open scoped Topology

variable {V E : Type} {M m : ℕ} {S : Finset (Fin M)}

def spinSplit (e : Fin m ≃ {i // i ∉ S}) :
    Spin (V × Fin M) ≃ (S → Spin V) × Spin (V × Fin m) where
  toFun s := (fun i v => s (v,i), fun a => s (a.1,e a.2))
  invFun u a := if hi : a.2 ∈ S then u.1 ⟨a.2,hi⟩ a.1 else u.2 (a.1,e.symm ⟨a.2,hi⟩)
  left_inv s := by
    funext a
    by_cases h : a.2 ∈ S <;> simp [h]
  right_inv u := by
    ext i <;> simp
    exact fun h => ((e i.2).property h).elim

theorem split_sum {A : Type} [Fintype A] (e : Fin m ≃ {i // i ∉ S})
    (f : A × Fin M → ℝ) :
    ∑ a, f a = (∑ i : S, ∑ a, f (a,i)) + ∑ b : A × Fin m, f (b.1,e b.2) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right (fun b : A × Fin m =>
    f (b.1,e b.2)), ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ S)]
  congr 1
  · apply Finset.sum_congr (Finset.ext fun _ => by simp); intros; rfl
  exact (e.sum_comp (fun i => ∑ a, f (a,i.val))).symm

variable [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ)

theorem split_Z (e : Fin m ≃ {i // i ∉ S}) (t : Wiring E m) :
    G.coverZ J h (extend e t) = (G.Z J h)^S.card * G.coverZ J h t := by
  classical
  let b := fun s : Spin V => exp (G.interaction J s + ∑ v, h v * sign (s v))
  have block : (G.Z J h)^S.card = ∑ u : S → Spin V, ∏ i, b (u i) := by
    rw [← Fintype.prod_sum (fun (_ : S) s => b s)]
    simp [Graph.Z, b]
  rw [block, Finset.sum_mul]
  unfold Graph.coverZ Graph.Z
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (S → Spin V) × Spin (V × Fin m) =>
    (∏ i, b (p.1 i)) * exp ((G.lift t).interaction (fun a => J a.1) p.2 +
      ∑ v, h v.1 * sign (p.2 v)))]
  apply Fintype.sum_equiv (spinSplit e)
  intro s
  dsimp only [b, spinSplit, Equiv.coe_fn_mk, Graph.interaction]
  rw [← exp_sum, ← exp_add, exp_eq_exp, split_sum e, split_sum e (A := V),
    Finset.sum_add_distrib]
  simp only [Graph.lift, on_rest, on_set e t _ (Subtype.coe_prop _)]
  ring

theorem empty_Z (t : Wiring E 0) : G.coverZ J h t = 1 := by
  simp [Graph.coverZ, Graph.Z, Graph.interaction]

open Faces
variable {G} (T : RootedTree G)

abbrev Chord := {e // ¬ T.IsTreeEdge e}
def liftTuple (w : Wiring (Chord T) M) : Wiring E M := (T.alignedEquiv.symm w).val

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem lift_extend (e : Fin m ≃ {i // i ∉ S}) (w : Wiring (Chord T) m) :
    liftTuple T (extend e w) = extend e (liftTuple T w) := by
  classical
  funext d
  by_cases h : T.IsTreeEdge d
  · apply Equiv.ext
    intro i
    by_cases hi : i ∈ S
    · rw [on_set _ _ _ hi]
      simp [liftTuple,RootedTree.alignedEquiv,h]
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    rw [← show (e j).val = i from congrArg Subtype.val hj, on_rest]
    simp [liftTuple,RootedTree.alignedEquiv,h]
  · simp [liftTuple,RootedTree.alignedEquiv,h,extend]

variable (pB : ℝ)

/-- Excess measured in units of the single-sheet gap. -/
def units (m : ℕ) (w : Wiring (Chord T) m) :=
  (log (G.coverZ J h (liftTuple T w)) - m * pB) / G.excess J h pB

theorem units_extend (ha : 0 < G.excess J h pB)
    (e : Fin m ≃ {i // i ∉ S}) (w : Wiring (Chord T) m) (hs : S.card + m = M) :
    units J h T pB M (extend e w) = S.card + units J h T pB m w := by
  unfold units
  rw [lift_extend, split_Z, log_mul (pow_ne_zero _ (G.Z_pos ..).ne')
    (G.coverZ_pos ..).ne', log_pow]
  have hM : (M:ℝ) = S.card + (m:ℝ) := by exact_mod_cast hs.symm
  rw [hM]
  field_simp
  unfold Graph.excess
  ring

theorem units_ratio (n : ℕ) (w : Wiring (Chord T) (n+1)) :
    units J h T pB (n+1) w / size n = G.normalized J h pB n (liftTuple T w) := by
  rw [units, Graph.normalized, div_right_comm, sub_div]
  rw [show ((n+1:ℕ):ℝ) = size n from rfl,mul_div_cancel_left₀ _ (size_pos n).ne']

theorem units_mem (H : ∀ n w, G.normalized J h pB n w ∈ Icc (0:ℝ) 1) :
    ∀ (m : ℕ) w, units J h T pB m w ∈ Icc 0 (m:ℝ) := by
  rintro (_|n) w
  · simp [units,empty_Z]
  have h' := H n (liftTuple T w)
  rw [← units_ratio] at h'
  exact ⟨by simpa using (le_div_iff₀ (size_pos n)).mp h'.1,
    by simpa only [one_mul, size] using (div_le_iff₀ (size_pos n)).mp h'.2⟩

open scoped Classical

omit [DecidableEq V] in
theorem chords (hc : G.support.Connected) :
    Fintype.card (Chord T) = G.cycleRank := by
  have hv := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨T.root⟩)
  have hh := T.card_treeEdges
  rw [Nat.card_eq_fintype_card] at hh
  unfold Chord Graph.cycleRank Graph.components
  rw [Fintype.card_subtype_compl,hh, SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc]
  omega

variable [DecidableEq E]

/-- Eliminating the tree variables preserves the mean of any invariant observable. -/
theorem align_invariant (f : Wiring E M → ℝ)
    (hf : ∀ w g, f (G.relabel w g) = f w) :
    mean Finset.univ f =
      mean Finset.univ (fun t : Wiring (Chord T) M => f (liftTuple T t)) := by
  let eqv : Wiring E M ≃ Wiring (Chord T) M × T.Potential M :=
    T.alignEquiv.trans (T.alignedEquiv.prodCongr (Equiv.refl _))
  have he : ∑ w : Wiring E M, f w =
      ∑ p : Wiring (Chord T) M × T.Potential M, f (liftTuple T p.1) := by
    symm
    apply Fintype.sum_equiv eqv.symm
    intro p
    exact (hf (liftTuple T p.1) p.2.1).symm
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_prod, Wiring.count, Wiring.count] at hc
  have hd : denom (Fintype.card E) M =
      denom (Fintype.card (Chord T)) M * Fintype.card (T.Potential M) := by
    unfold denom
    exact_mod_cast hc
  have hp : (0:ℝ) < Fintype.card (T.Potential M) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨fun _ => 1,rfl⟩⟩)
  unfold mean
  rw [he,hd,Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem align_mean (f : ℝ → ℝ) :
    mean Finset.univ (fun w : Wiring E M => f (G.coverZ J h w)) =
      mean Finset.univ (fun t : Wiring (Chord T) M => f (G.coverZ J h (liftTuple T t))) :=
  align_invariant T _ fun w g => congrArg f (G.coverZ_relabel J h w g)

end IsingGraphCovers.Residual
