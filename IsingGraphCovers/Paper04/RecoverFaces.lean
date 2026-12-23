module
public import IsingGraphCovers.Paper04.FaceOrders

/-! Recovering four sets of face labels from a wiring bounds the ordering multiplicity. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.FourFaces
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Residual
variable {m k : ℕ} {a : Plan m k} {w : Wiring Three m} {r s t : E} {p f : Perm m}

theorem different (a : Plan m k) {r s : E} (ne : r ≠ s) (i j : Fin k) :
    a (r,i) ≠ a (s,j) := fun e => ne (congrArg Prod.fst (a.injective e))

theorem Pairing.fixed_iff (h : Pairing a r s t f p) (st : s ≠ t) (i : Fin m) :
    p i = i ↔ ∃ j, i = a (r,j) := by
  refine ⟨fun e => ?_,by rintro ⟨j,rfl⟩; exact h.1 j⟩
  by_contra no
  by_cases v : ∃ j, i = a (s,j)
  · obtain ⟨j,rfl⟩ := v
    exact different a st j j (e.symm.trans (h.2.1 j))
  exact (h.2.2 i no v).1 e

theorem event.free (h : event a w) : w ∈ Residual.free Three m := by
  refine (mem_filter_univ _).mpr (eq_empty_of_forall_notMem fun i hi => ?_)
  obtain ⟨j,e⟩ := (h.1.fixed_iff (by decide) i).mp ((mem_fixed ..).mp hi third)
  obtain ⟨l,g⟩ := (h.2.1.fixed_iff (by decide) i).mp ((mem_fixed ..).mp hi fifth)
  exact different a (by decide : (0:E) ≠ 2) j l (e.symm.trans g)

theorem event.derange (h : event a w) (i : Fin m) : w fifth (w third i) ≠ i := by
  intro eq
  by_cases b : ∃ j, w third i = a (2,j)
  · obtain ⟨j,e⟩ := b
    rw [e,h.2.1.1] at eq
    obtain ⟨l,g⟩ := (h.1.fixed_iff (by decide) i).mp (e.trans eq)
    exact different a (by decide : (2:E) ≠ 0) j l (eq.trans g)
  by_cases c : ∃ j, w third i = a (4,j)
  · obtain ⟨j,e⟩ := c
    rw [e,h.2.1.2.1] at eq
    have u := (w third).injective ((h.1.2.1 j).trans e.symm)
    exact different a (by decide : (5:E) ≠ 3) j j (eq.trans u.symm)
  exact (h.2.1.2.2 _ b c).2 (eq.trans ((w third).symm_apply_apply i).symm)

theorem event.last (h : event a w) (i : Fin m) :
    w fourth i = w fifth (w third i) ↔ ∃ j, i = a (3,j) := by
  constructor
  · intro eq
    by_contra no
    by_cases b : ∃ j, i = a (1,j)
    · obtain ⟨j,rfl⟩ := b
      exact h.derange _ (eq.symm.trans (h.2.2.1 j))
    exact (h.2.2.2.2 i b no).2 eq
  rintro ⟨j,rfl⟩
  rw [h.2.2.2.1,h.1.2.1,h.2.1.2.1]

def row : V → E := ![0,1,2,3]

theorem event.same (h : event a w) {b : Plan m k} (hb : event b w) (e : V) (i : Fin k) :
    ∃ j, b (row e,i) = a (row e,j) := by
  fin_cases e
  · exact (h.1.fixed_iff (by decide) _).mp (hb.1.1 i)
  · exact (h.2.2.fixed_iff (by decide) _).mp (hb.2.2.1 i)
  · exact (h.2.1.fixed_iff (by decide) _).mp (hb.2.1.1 i)
  exact (h.last _).mp ((hb.last _).mpr ⟨i,rfl⟩)

def parent : E → V := ![0,1,2,3,3,3]

def reorder (a : Plan m k) (perm : V → Perm k) : Plan m k where
  toFun i := a (i.1,perm (parent i.1) i.2)
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨rfl,u⟩ := Prod.mk.inj (a.injective e)
    exact Prod.ext rfl ((perm _).injective u)

theorem event.reorder (h : event a w) {b : Plan m k} (hb : event b w) :
    ∃ perm, FourFaces.reorder a perm = b := by
  choose z hz using h.same hb
  have inj (e) : Function.Injective (z e) := by
    intro i j he
    exact (Prod.mk.inj (b.injective ((hz e i).trans (by rw [he,← hz])))).2
  let perm (e) := Equiv.ofBijective (z e) (Finite.injective_iff_bijective.mp (inj e))
  refine ⟨perm,?_⟩
  apply Function.Embedding.ext
  rintro ⟨e,i⟩
  change a (e,z (parent e) i) = b (e,i)
  fin_cases e
  · exact (hz 0 i).symm
  · exact (hz 1 i).symm
  · exact (hz 2 i).symm
  · exact (hz 3 i).symm
  · exact (h.1.2.1 _).symm.trans ((congrArg (w third) (hz 3 i).symm).trans (hb.1.2.1 i))
  exact (h.2.2.2.1 _).symm.trans ((congrArg (w fourth) (hz 3 i).symm).trans (hb.2.2.2.1 i))

theorem orders_le (w : Wiring Three m) (k : ℕ) :
    (univ.filter fun a : Plan m k => w ∈ trials a).card ≤ k.factorial^4 := by
  by_cases hit : ∃ a : Plan m k, event a w
  · obtain ⟨a,h⟩ := hit
    have e : (univ : Finset (V → Perm k)).card = k.factorial^4 := by
      simp [V,Perm,Fintype.card_perm]
    rw [← e]
    apply card_le_card_of_surjOn (reorder a)
    intro b hb
    obtain ⟨perm,u⟩ := h.reorder (mem_filter.mp (mem_filter.mp hb).2).2
    exact ⟨perm,mem_univ _,u⟩
  push Not at hit
  simp [trials,hit]

end IsingGraphCovers.Tetrahedron.FourFaces
