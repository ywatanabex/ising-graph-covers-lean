module
public import IsingGraphCovers.Paper02.Packing

/-! Reserve one edge on each shortest circuit and each packed circuit.
The latter are decoded first. Substitution along a shortest circuit then
recovers its own edge in at most gR steps. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit.Packing
open Finset Hidden CycleLift
open scoped Classical
variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V] {G : Graph V E}
    {m g R : ℕ} {w : Wiring E m}

private theorem marks {α : Type} [DecidableEq α] {B : Finset (Finset α)}
    (sep : ∀ C ∈ B, ∀ D ∈ B, ∀ a ∈ C, a ∈ D → C = D)
    (good : α → Prop) (ok : ∀ C ∈ B, ∃ a ∈ C, good a) :
    ∃ F : Finset α, F.card = B.card ∧
      ∀ a ∈ F, good a ∧ ∃ C ∈ B, a ∈ C ∧ ∀ b ∈ F, b ∈ C → b = a := by
  choose a ha good' using fun C : ↥B => ok C C.property
  have inj : Function.Injective a := by
    intro c d eq
    exact Subtype.ext (sep _ c.property _ d.property _ (ha c) (eq.symm ▸ ha d))
  refine ⟨B.attach.image a,by rw [card_image_of_injective _ inj,card_attach],?_⟩
  intro e he
  obtain ⟨C,_,rfl⟩ := mem_image.mp he
  refine ⟨good' C,_,C.property,ha C,?_⟩
  intro b hb h
  obtain ⟨D,_,rfl⟩ := mem_image.mp hb
  exact congrArg a (Subtype.ext (sep _ D.property _ C.property _ (ha D) h))

theorem reserve (hg : 1 ≤ g) (hr : 1 ≤ R)
    (sep : Separated (G.lift w) g) {P : Finset (Inputs E m)}
    (co : Compatible (shortest (G.lift w) g) P)
    (hp : ∀ C ∈ P, IsCircuit (G.lift w) C ∧ g < C.card ∧ C.card ≤ R) :
    (shortest (G.lift w) g).card + P.card ≤ capacity G w (g*R) := by
  let S := shortest (G.lift w) g
  have clear (A) (ha : A ∈ S) : ∃ a ∈ A, ∀ C ∈ P, a ∉ C := by
    have circ := (mem_filter.mp (mem_filter.mp ha).1).2
    by_cases ne : ∃ C ∈ P, ¬ Disjoint C A
    · obtain ⟨C,hC,c⟩ := ne
      have no : ¬ A ⊆ C := by
        intro sub
        have rev := (hp C hC).1.2.2 A sub circ.1 circ.2.1
        have le := card_le_card rev
        rw [(mem_filter.mp ha).2] at le
        exact (hp C hC).2.1.not_ge le
      obtain ⟨a,aa,ac⟩ := Finset.not_subset.mp no
      refine ⟨a,aa,fun D hD d => ?_⟩
      by_cases eq : C = D
      · exact ac (eq.symm ▸ d)
      exact disjoint_left.mp (co C hC D hD eq) (touch ha c aa) d
    obtain ⟨a,aa⟩ := circ.1
    exact ⟨a,aa,fun C hC h => ne ⟨C,hC,not_disjoint_iff.mpr ⟨a,h,aa⟩⟩⟩
  have pd : ∀ C ∈ P, ∀ D ∈ P, ∀ a ∈ C, a ∈ D → C = D := by
    intro C c D d a u v
    exact by_contra fun n => disjoint_left.mp (co C c D d n) (self C u) v
  obtain ⟨F,f,ff⟩ := marks sep (fun a => ∀ C ∈ P, a ∉ C) clear
  obtain ⟨D,d,dd⟩ := marks pd (fun _ => True) (fun C h => by
    obtain ⟨a,ha⟩ := (hp C h).1.1
    exact ⟨a,ha,trivial⟩)
  have dis : Disjoint F D := by
    apply disjoint_left.mpr
    intro a u v
    obtain ⟨C,c,h,_⟩ := (dd a v).2
    exact (ff a u).1 C c h
  have long (a) (ha : a ∈ D) :
      Route G w (F ∪ D) R (G.src a.1,a.2) (G.dst a.1,w a.1 a.2) := by
    obtain ⟨C,c,h,uniq⟩ := (dd a ha).2
    apply (detours (hp C c).1 (hp C c).2.2).2 a h
    intro b hb v
    rcases mem_union.mp hb with h|h
    · exact False.elim ((ff b h).1 _ c v)
    exact uniq b h v
  have short : Short G w (g*R) (F ∪ D) := by
    intro a h
    rcases mem_union.mp h with h|h
    · obtain ⟨C,c,hc,uniq⟩ := (ff a h).2
      obtain ⟨b,e⟩ := mem_filter.mp c
      apply ((detours (mem_filter.mp b).2 e.le).2 a hc F uniq).substitute
      rintro ⟨x,i⟩ no
      by_cases u : (x,i) ∈ D
      · exact long _ u
      exact (Route.fwd (show (x,i) ∉ F ∪ D by simp [u,no]) Route.stay :
        Route G w (F ∪ D) 1 _ _).mono hr
    exact (long _ h).mono (Nat.le_mul_of_pos_left _ hg)
  simpa only [card_union_of_disjoint dis,f,d] using short.le

end IsingGraphCovers.Circuit.Packing
