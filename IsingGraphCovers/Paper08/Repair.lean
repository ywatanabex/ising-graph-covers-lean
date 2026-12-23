module

public import IsingGraphCovers.Common.Graph

/-! Equivariant completion for Lemma 5.6. Complete a partial injection by closing
each directed path to a cycle. This construction respects every symmetry. -/
@[expose] public section
namespace IsingGraphCovers.Repair
open Relation Function Finset

variable {X : Type} {R : X → X → Prop}

def Functional (R : X → X → Prop) := ∀ ⦃x y z⦄, R x y → R x z → y = z
def Sink (R : X → X → Prop) (x : X) := ∀ z, ¬ R x z
def Close (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∨ (Sink R x ∧ Sink (swap R) y ∧ ReflTransGen R y x)

private theorem sink_unique (hf : Functional R) {x y z : X}
    (h : ReflTransGen R x y) (hy : Sink R y) (k : ReflTransGen R x z) (hz : Sink R z) :
    y = z := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases k.cases_head with e|⟨a,ha,_⟩
    · exact e
    · exact (hy a ha).elim
  | @head u v huv _ ih =>
    rcases k.cases_head with e|⟨a,ha,ka⟩
    · subst u; exact (hz v huv).elim
    · apply ih; rw [hf huv ha]; exact ka

private theorem closed_functional (hf : Functional R) (hi : Functional (swap R)) :
    Functional (Close R) := by
  intro x y z h k
  rcases h with h|⟨s,t,r⟩ <;> rcases k with k|⟨u,v,p⟩
  · exact hf h k
  · exact (u y h).elim
  · exact (s z k).elim
  · exact sink_unique hi (ReflTransGen.swap x y r) t (ReflTransGen.swap x z p) v

private theorem close_flip {x y : X} (h : Close R x y) : Close (swap R) y x := by
  rcases h with h|⟨s,t,r⟩
  · exact Or.inl h
  · exact Or.inr ⟨t,s,ReflTransGen.swap x y r⟩

private theorem close_total [Finite X] (hf : Functional R) (x : X) : ∃ y, Close R x y := by
  by_cases hs : Sink R x
  · let A := {u // ReflTransGen R u x}
    by_contra h
    have prev (u : A) : ∃ v : A, R v.val u.val := by
      by_contra hp
      exact h ⟨u.val, Or.inr ⟨hs, fun z hz => hp ⟨⟨z, u.property.head hz⟩, hz⟩, u.property⟩⟩
    choose f hprev using prev
    have inj : Injective f := by
      intro a b e
      have ha := hprev a
      rw [e] at ha
      exact Subtype.ext (hf ha (hprev b))
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj ⟨x,.refl⟩
    have ht := hprev u
    rw [hu] at ht
    exact hs _ ht
  · unfold Sink at hs
    push Not at hs
    obtain ⟨y,hy⟩ := hs
    exact ⟨y,Or.inl hy⟩

variable {K : Type} [Group K] [MulAction K X]

private theorem close_equivariant (eq : ∀ (a : K) x y, R x y → R (a • x) (a • y))
    (a : K) {x y : X} (h : Close R x y) : Close R (a • x) (a • y) := by
  rcases h with h|⟨s,t,r⟩
  · exact Or.inl (eq a x y h)
  · refine Or.inr ⟨fun z hz => s (a⁻¹ • z) ?_, fun z hz => t (a⁻¹ • z) ?_, ?_⟩
    · simpa using eq a⁻¹ _ _ hz
    · simpa [swap] using eq a⁻¹ _ _ hz
    · exact ReflTransGen.lift (a • ·) (eq a) _ _ r

theorem equivariant_extension [Finite X] (hf : Functional R) (hi : Functional (swap R))
    (eq : ∀ (a : K) x y, R x y → R (a • x) (a • y)) :
    ∃ Q : Equiv.Perm X, (∀ (a : K) x, Q (a • x) = a • Q x) ∧ ∀ x y, R x y → Q x = y := by
  choose f h using close_total hf
  have inj : Injective f := by
    intro x y e
    have hx := close_flip (h x)
    rw [e] at hx
    exact closed_functional hi hf hx (close_flip (h y))
  refine ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, ?_, ?_⟩
  · exact fun a x => closed_functional hf hi (h _) (close_equivariant eq a (h x))
  · exact fun x y r => closed_functional hf hi (h x) (Or.inl r)

end IsingGraphCovers.Repair
