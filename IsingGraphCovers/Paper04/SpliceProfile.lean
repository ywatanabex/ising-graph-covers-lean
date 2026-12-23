module
public import IsingGraphCovers.Paper04.Splice

/-! Eligible slots preserve all existing diamonds. A new one is the only extra mark. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

variable {m : ℕ} {w : Wiring E m} {e : E} {i : Fin m}

def chooseColour (w : Wiring E m) (e : E) := (marksIn w).filter fun p => p.1 = e

def slots (w : Wiring E m) (e : E) : Finset (Fin m) :=
  (((marksIn w).filter fun p => ¬ p.1 = e).image fun p => p.2 (base.src e))ᶜ

theorem slot_count (no : ¬ base.HasSheet w) (e : E) :
    (slots w e).card = m-count (profile w)+profile w e := by
  have bd := budget no
  rw [count_eq] at bd ⊢
  have eq := card_filter_add_card_filter_not (s := marksIn w) (fun p => p.1 = e)
  rw [slots,card_compl,Fintype.card_fin,card_image_of_injOn]
  · unfold profile
    omega
  intro p hp q hq u
  exact unique no (mem_filter.mp hp).1 (mem_filter.mp hq).1
    ⟨_,mem_filter.mpr ⟨mem_univ _,u⟩⟩

def raiseMark (p : Mark m) : Mark (m+1) := (p.1,fun v => (p.2 v).succ)

theorem raise_inj : Function.Injective (raiseMark (m := m)) := by
  intro p q eq
  exact Prod.ext (congrArg (fun r : Mark (m+1) => r.1) eq)
    (funext fun v => Fin.succ_injective _ (congrFun (congrArg Prod.snd eq) v))

theorem survives (hi : i ∈ slots w e) {p : Mark m} (hp : p ∈ marksIn w) :
    raiseMark p ∈ marksIn (splice w e i) := by
  have a := (mem_filter.mp hp).2
  apply (mem_filter_univ _).mpr
  change Fits _ (fun v => (p.2 v).succ) (shape p.1)
  intro k hk
  have u : k ≠ e ∨ p.2 (base.src k) ≠ i := by
    by_cases h : k = e
    · subst k
      exact .inr fun he => (mem_compl.mp hi)
        (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,(mem_erase.mp hk).1.symm⟩,he⟩)
    exact .inl h
  rw [untouched _ _ _ _ _ u,a _ hk]

theorem inherited (hc : (base.lift w).support.Connected)
    {p : Mark (m+1)} (hp : p ∈ marksIn (splice w e i))
    (ne : p ≠ (e,fun _ => 0)) :
    ∃ r ∈ marksIn w, raiseMark r = p := by
  have no := connected_no_section conn rank_ge
    (show 1 < m+1 by have := i.isLt; omega) (splice_connected hc e i)
  have nz (v) : p.2 v ≠ 0 := fun h =>
    ne (unique no hp (new_mark ..) ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  choose u hu using fun v => Fin.exists_succ_eq_of_ne_zero (nz v)
  refine ⟨(p.1,u),(mem_filter_univ _).mpr ?_,Prod.ext rfl (funext hu)⟩
  change Fits w u (shape p.1)
  intro a ha
  have h := (mem_filter.mp hp).2 a ha
  rw [← hu,← hu] at h
  have k : a ≠ e ∨ u (base.src a) ≠ i := by
    by_cases r : a = e
    · subst a
      exact .inr fun eq => by rw [eq,(along ..).2] at h; exact (Fin.succ_ne_zero _) h.symm
    exact .inl r
  rw [untouched _ _ _ _ _ k] at h
  exact Fin.succ_injective _ h

def bump (d : E → ℕ) (e a : E) := d a + if a = e then 1 else 0

theorem bump_count (d : E → ℕ) (e : E) : count (bump d e) = count d + 1 := by
  simp [count,bump,sum_add_distrib]

theorem new_profile (hc : (base.lift w).support.Connected) (hi : i ∈ slots w e) :
    profile (splice w e i) = bump (profile w) e := by
  have eq : marksIn (splice w e i) =
      insert (e,fun _ => 0) ((marksIn w).image raiseMark) := by
    ext p
    rw [mem_insert,mem_image]
    exact ⟨fun h => or_iff_not_imp_left.mpr (inherited hc h),
      fun h => h.elim (fun a => a.symm ▸ new_mark ..)
        (by rintro ⟨r,hr,rfl⟩; exact survives hi hr)⟩
  have out : (e,fun _ => 0) ∉ (marksIn w).image raiseMark := by
    intro h
    obtain ⟨p,_,a⟩ := mem_image.mp h
    exact Fin.succ_ne_zero (p.2 0) (congrFun (congrArg Prod.snd a) 0)
  funext a
  rw [profile,eq,filter_insert,filter_image]
  split
  · next h =>
      rw [card_insert_of_notMem (by
        intro k
        obtain ⟨r,hr,he⟩ := mem_image.mp k
        exact out (mem_image.mpr ⟨r,(mem_filter.mp hr).1,he⟩)),card_image_of_injective _ raise_inj]
      rw [bump,ite_eq_left (show a = e from h.symm)]
      rfl
  · next h =>
      rw [card_image_of_injective _ raise_inj,bump,ite_eq_right (show a ≠ e from Ne.symm h),add_zero]
      rfl

end IsingGraphCovers.Tetrahedron.Diamond
