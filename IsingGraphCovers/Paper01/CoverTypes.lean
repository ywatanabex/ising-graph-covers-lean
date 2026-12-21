module
public import IsingGraphCovers.Paper01.OrbitClasses

/-! Construct the actual connected types, with strict excess required only on connected covers. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

open Faces Residual
variable {V E : Type} {G : Graph V E} {m d k : ℕ}

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Kind (D : Type) [Fintype D] [DecidableEq D] := Σ m, Class D m

def bySize (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) : Finset (Kind D) :=
  Finset.univ.image fun C : Class D m => (⟨m,C⟩ : Kind D)

theorem mem_size (i : Kind D) (m : ℕ) : i ∈ bySize D m ↔ i.1 = m := by
  rcases i with ⟨d,C⟩
  rw [bySize,Finset.mem_image]
  constructor
  · rintro ⟨c,_,e⟩
    exact (congrArg Sigma.fst e).symm
  rintro rfl
  exact ⟨C,Finset.mem_univ _,rfl⟩

def baseClass (D : Type) [Fintype D] [DecidableEq D] : Class D 1 :=
  classOf (fun _ => 1) ⟨one_pos,fun _ _ i j hi => (Subsingleton.elim i j) ▸ hi⟩

open PhaseDiagram
variable [Fintype E] [Fintype V] [DecidableEq V] (T : RootedTree G)
    {J : E → ℝ} {h : V → ℝ} {pB : ℝ}

/-- Positive excess on connected covers, including the one-sheet cover. -/
def Strict (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ) : Prop :=
  ∀ (m : ℕ) (w : Wiring E m), (G.lift w).support.Connected → m*pB < log (G.coverZ J h w)

theorem positive (H : Strict G J h pB) (u : Wiring (Chord T) d) (hu : Single u) :
    0 < excessSum T J h pB d u :=
  sub_pos.mpr (H d _ ((connected_tuple ..).mpr hu))

theorem excess_nonneg (H : Strict G J h pB) (m : ℕ) (w : Wiring (Chord T) m) :
    0 ≤ excessSum T J h pB m w := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases z : m = 0
    · subst m
      simp [excessSum,empty_Z]
    let i : Fin m := ⟨0,Nat.pos_of_ne_zero z⟩
    let S := piece w i
    have hb : Block w S := piece_block w i
    let l := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let r := complement S
    obtain ⟨u,v,e⟩ := decompose l r hb.2.1
    rw [← e] at hb ⊢
    rw [excess_join]
    exact add_nonneg (positive T H _ ((block_join ..).mp hb)).le
      (ih _ (Nat.sub_lt (Nat.pos_of_ne_zero z) (Finset.card_pos.mpr hb.1)) v)

include T in
theorem all_nonneg (H : Strict G J h pB) (m : ℕ) (w : Wiring E m) :
    m*pB ≤ log (G.coverZ J h w) := by
  obtain ⟨g,a,eq,_⟩ := T.tree_alignment w
  let v : T.Aligned m := ⟨G.relabel w g,a⟩
  have hc := excess_nonneg T H m (T.alignedEquiv v)
  unfold excessSum liftTuple at hc
  rw [Equiv.symm_apply_apply] at hc
  rw [← eq J h]
  exact sub_nonneg.mp hc

variable [DecidableEq E]

def table (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB) : Types (Kind (Chord T)) where
  b := G.cycleRank - (1:ℝ)
  pos := sub_pos.mpr (by exact_mod_cast (show 1 < G.cycleRank from hr))
  d i := i.1
  degree i := (rep_single i.2).1
  block := bySize _
  mem := mem_size
  one := ⟨1,baseClass _⟩
  base := rfl
  Δ i := excessSum T J h pB i.1 (rep i.2) / i.1
  gain i := div_pos (positive T H _ (rep_single i.2)) (by exact_mod_cast (rep_single i.2).1)
  cost i := log (deck (rep i.2)).card
  aut i := log_le_log (by exact_mod_cast deck_pos (rep i.2))
    (by exact_mod_cast deck_bound (rep_single i.2))

theorem table_sum (hr : 2 ≤ G.cycleRank) (H : Strict G J h pB) (t : ℝ) (N m : ℕ) :
    (table T hr H).B t N m = connSum (mass T J h pB t N) m / m.factorial := by
  have inv (w : Wiring (Chord T) m) g : mass T J h pB t N m (rename g w) = mass T J h pB t N m w := by
    rw [mass,mass,excessSum,excessSum,rename_lift,Graph.coverZ_relabel]
  rw [class_sum _ inv,Types.B]
  let i := fun c : Class (Chord T) m => (⟨m,c⟩ : Kind (Chord T))
  change ∑ a ∈ Finset.univ.image i, _ = _
  rw [Finset.sum_image (show Set.InjOn i _ from fun a _ b _ h => by simpa [i] using h)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp : 0 < ((deck (rep c)).card:ℝ) := by exact_mod_cast deck_pos (rep c)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (rep_single c).1
  simp only [Types.term,table,i,mass,exp_sub,exp_log hp]
  congr 2
  field_simp

end IsingGraphCovers.Orbits
