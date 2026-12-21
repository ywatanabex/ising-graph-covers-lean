module
public import IsingGraphCovers.Paper01.Conjugate

/-! The connected type table uses simultaneous conjugacy classes.
The weight of a class after division by m! is its mass divided by its deck order. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical


variable {D : Type} {m : ℕ} [Fintype D]

def orbit (w : Wiring D m) : Finset (Wiring D m) :=
  Finset.univ.image fun g => rename g w

theorem mem_orbit {v w : Wiring D m} : v ∈ orbit w ↔ ∃ g, rename g w = v := by
  simp [orbit]

theorem orbit_eq (v w : Wiring D m) : orbit v = orbit w ↔ v ∈ orbit w := by
  constructor
  · intro e
    rw [← e]
    exact mem_orbit.mpr ⟨1,rename_one _⟩
  intro h
  obtain ⟨g,rfl⟩ := mem_orbit.mp h
  ext u
  rw [mem_orbit,mem_orbit]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*g,rename_mul ..⟩
  rintro ⟨a,rfl⟩
  exact ⟨a*g⁻¹,by rw [← rename_mul,inv_mul_cancel_right]⟩

theorem orbit_card (w : Wiring D m) :
    (orbit w).card * (deck w).card = m.factorial := by
  let F := fun g => rename g w
  have h (g) (_ : g ∈ (Finset.univ : Finset (Equiv.Perm (Fin m)))) : F g ∈ orbit w :=
    mem_orbit.mpr ⟨g,rfl⟩
  have c (v) (hv : v ∈ orbit w) :
      (Finset.univ.filter (fun g => F g = v)).card = (deck w).card := by
    obtain ⟨a,rfl⟩ := mem_orbit.mp hv
    apply Finset.card_bij' (fun g _ => a⁻¹*g) (fun g _ => a*g)
    · intro g hg
      apply mem_deck.mpr
      rw [rename_mul,show rename g w = rename a w from (Finset.mem_filter.mp hg).2,← rename_mul]
      simp
    · intro g hg
      apply (Finset.mem_filter_univ _).mpr
      rw [show F (a*g) = _ from rename_mul a g w,mem_deck.mp hg]
    · intros; group
    · intros; group
  have e := Finset.sum_fiberwise_of_maps_to h (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin] at e
  rw [Finset.sum_congr rfl c,Finset.sum_const,smul_eq_mul] at e
  exact e

variable [DecidableEq D]

def classes (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) :=
  (transitive D m).image orbit

abbrev Class (D : Type) [Fintype D] [DecidableEq D] (m : ℕ) := ↥(classes D m)

theorem has_rep (C : Class D m) : ∃ w, Single w ∧ orbit w = C.val := by
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp C.property
  exact ⟨w,(Finset.mem_filter.mp hw).2,e⟩

def rep (C : Class D m) := Classical.choose (has_rep C)
theorem rep_single (C : Class D m) : Single (rep C) := (Classical.choose_spec (has_rep C)).1
theorem rep_class (C : Class D m) : orbit (rep C) = C.val := (Classical.choose_spec (has_rep C)).2

def classOf (w : Wiring D m) (h : Single w) : Class D m :=
  ⟨orbit w,Finset.mem_image.mpr ⟨w,(Finset.mem_filter_univ _).mpr h,rfl⟩⟩

theorem class_eq (C : Class D m) :
    (transitive D m).filter (fun w => orbit w = C.val) = orbit (rep C) := by
  ext w
  rw [Finset.mem_filter,← rep_class C,orbit_eq]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  obtain ⟨g,rfl⟩ := mem_orbit.mp hv
  exact (Finset.mem_filter_univ _).mpr (renamed_single (rep_single C) g)

theorem class_sum (f : ∀ m, Wiring D m → ℝ)
    (hf : ∀ (w : Wiring D m) g, f m (rename g w) = f m w) :
    connSum f m / m.factorial = ∑ C : Class D m, f m (rep C) / (deck (rep C)).card := by
  have h (w) (hw : w ∈ transitive D m) : orbit w ∈ classes D m := Finset.mem_image_of_mem _ hw
  rw [connSum,← Finset.sum_fiberwise_of_maps_to h,Finset.sum_div,
    Finset.sum_subtype _ (fun x => Iff.rfl : ∀ x, x ∈ classes D m ↔ x ∈ classes D m)]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [class_eq C]
  have c (w) (hw : w ∈ orbit (rep C)) : f m w = f m (rep C) := by
    obtain ⟨g,rfl⟩ := mem_orbit.mp hw
    exact hf ..
  rw [Finset.sum_congr rfl c,Finset.sum_const,nsmul_eq_mul]
  have p : 0 < ((deck (rep C)).card:ℝ) := by exact_mod_cast deck_pos (rep C)
  rw [div_eq_div_iff (by positivity) p.ne',mul_right_comm,← Nat.cast_mul,orbit_card,mul_comm]

end IsingGraphCovers.Orbits
