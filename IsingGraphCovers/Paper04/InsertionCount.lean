module
public import IsingGraphCovers.Paper04.SpliceProfile

/-! Double counting the insertion of a distinguished diamond with arbitrary labels. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

variable {m : ℕ} {w : Wiring E m}

def population (m : ℕ) (d : E → ℕ) :=
  univ.filter fun w : Wiring E m => (base.lift w).support.Connected ∧ profile w = d

def labels (g : V → Equiv.Perm (Fin m)) : Mark m ≃ Mark m where
  toFun p := (p.1,fun v => g v (p.2 v))
  invFun p := (p.1,fun v => (g v).symm (p.2 v))
  left_inv p := by simp
  right_inv p := by simp

theorem relabel_marks (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) (p : Mark m) :
    labels g p ∈ marksIn (base.relabel w g) ↔ p ∈ marksIn w := by
  rw [marksIn,mem_filter,marksIn,mem_filter,and_iff_right (mem_univ _),and_iff_right (mem_univ _)]
  change Fits _ (fun v => g v (p.2 v)) (shape p.1) ↔ Fits w p.2 (shape p.1)
  simp only [Fits,Graph.relabel_step,Equiv.apply_eq_iff_eq]

theorem relabel_profile (w : Wiring E m) (g : V → Equiv.Perm (Fin m)) :
    profile (base.relabel w g) = profile w := by
  funext a
  symm
  apply card_bij (fun p _ => labels g p)
  · intro p hp
    exact mem_filter.mpr ⟨(relabel_marks w g p).mpr (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · exact fun _ _ _ _ h => (labels g).injective h
  intro p hp
  obtain ⟨r,rfl⟩ := (labels g).surjective p
  exact ⟨r,mem_filter.mpr ⟨(relabel_marks ..).mp (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩,rfl⟩

def rename (s : V → Fin (m+1)) (v : V) := Equiv.swap 0 (s v)

def inserted (e : E) (p : Wiring E m × (Fin m × (V → Fin (m+1)))) :=
  (base.relabel (splice p.1 e p.2.1) (rename p.2.2), (e,p.2.2))

theorem inserted_inj (e : E) : Function.Injective (inserted (m := m) e) := by
  rintro ⟨w,i,s⟩ ⟨u,j,t⟩ h
  have eq : s = t := congrArg (fun r => r.2.2) h
  subst t
  have k : base.relabel (splice w e i) (rename s) =
      base.relabel (splice u e j) (rename s) := congrArg Prod.fst h
  have a : splice w e i = splice u e j := by
    funext d
    apply Equiv.ext
    intro x
    apply (rename s (base.dst d)).injective
    rw [← Graph.relabel_step,k,Graph.relabel_step]
  obtain ⟨rfl,rfl⟩ := recover a
  rfl

theorem insert_bound (hm : 1 < m) (d : E → ℕ) (e : E) :
    (population m d).card * ((m-count d+d e)*(m+1)^4) ≤
      (population (m+1) (bump d e)).card * (d e+1) := by
  let A := population m d
  let B := population (m+1) (bump d e)
  let U := fun w : Wiring E m => slots w e ×ˢ (univ : Finset (V → Fin (m+1)))
  let W := fun w : Wiring E (m+1) => chooseColour w e
  let L := (A ×ˢ univ).filter fun p => p.2 ∈ U p.1
  let R := (B ×ˢ univ).filter fun p => p.2 ∈ W p.1
  have bd : L.card ≤ R.card := by
    apply card_le_card_of_injOn (inserted e) _ (inserted_inj e).injOn
    rintro ⟨w,i,s⟩ hp
    obtain ⟨h,k⟩ := mem_filter.mp hp
    obtain ⟨hc,hd⟩ := (mem_filter.mp (mem_product.mp h).1).2
    have hi : i ∈ slots w e := (mem_product.mp k).1
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨(mem_filter_univ _).mpr ⟨?_,?_⟩,mem_univ _⟩,?_⟩
    · exact (connected_relabel ..).mpr (splice_connected hc e i)
    · change profile (base.relabel (splice w e i) (rename s)) = _
      rw [relabel_profile,new_profile hc hi,hd]
    · have z := (relabel_marks _ (rename s) _).mpr (new_mark w e i)
      rw [show labels (rename s) (e,fun _ => 0) = (e,s) by
        apply Prod.ext rfl; funext v; simp [labels,rename]] at z
      exact mem_filter.mpr ⟨z,rfl⟩
  have split {α β : Type} [Fintype β] [DecidableEq β] (S : Finset α) (F : α → Finset β) :
      ((S ×ˢ univ).filter fun p => p.2 ∈ F p.1).card = ∑ a ∈ S, (F a).card := by
    rw [← card_sigma]
    symm
    refine card_bij (fun p _ => (p.1,p.2)) ?_ ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sigma.mp hp).1,mem_univ _⟩,
        (mem_sigma.mp hp).2⟩
    · rintro ⟨x,y⟩ _ ⟨z,v⟩ _ h
      simp at h
      simp [h]
    rintro ⟨x,y⟩ h
    exact ⟨⟨x,y⟩,mem_sigma.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,rfl⟩
  have l (w) (hw : w ∈ A) : (U w).card = (m-count d+d e)*(m+1)^4 := by
    obtain ⟨hc,eq⟩ := (mem_filter.mp hw).2
    rw [show U w = _ from rfl,card_product,slot_count (connected_no_section conn rank_ge hm hc),eq]
    simp [V]
  have r (w) (hw : w ∈ B) : (W w).card = d e+1 := by
    change profile w e = _
    rw [(mem_filter.mp hw).2.2,bump,ite_eq_left rfl]
  unfold L R at bd
  rw [split A U,split B W,sum_congr rfl l,sum_congr rfl r,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at bd
  exact bd

end IsingGraphCovers.Tetrahedron.Diamond
