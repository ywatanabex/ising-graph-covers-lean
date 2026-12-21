module
public import IsingGraphCovers.Paper01.OrbitPressure

/-! Components of a tuple of sheet permutations. Invariant predicates
allow us to work with the empty remainder as well. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set
open scoped Topology Classical

variable {D : Type} {m d k : ℕ}

def Stable (w : Wiring D m) (P : Fin m → Prop) := ∀ e i, P (w e i) ↔ P i

def Single (w : Wiring D m) : Prop :=
  0 < m ∧ ∀ P, Stable w P → ∀ i j, P i → P j

def Block (w : Wiring D m) (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ Stable w (· ∈ S) ∧ ∀ P, Stable w P → ∀ i ∈ S, ∀ j ∈ S, P i → P j

def piece (w : Wiring D m) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∀ P, Stable w P → P i → P j

theorem mem_piece (w : Wiring D m) (i j : Fin m) :
    j ∈ piece w i ↔ ∀ P, Stable w P → P i → P j := Finset.mem_filter_univ _

theorem self_mem (w : Wiring D m) (i : Fin m) : i ∈ piece w i :=
  (mem_piece ..).mpr fun _ _ h => h

theorem stable_piece (w : Wiring D m) (i : Fin m) : Stable w (· ∈ piece w i) := by
  intro e j
  simp only [mem_piece]
  exact ⟨fun a P h hi => (h e j).mp (a P h hi),fun a P h hi => (h e j).mpr (a P h hi)⟩

theorem piece_block (w : Wiring D m) (i : Fin m) : Block w (piece w i) := by
  refine ⟨⟨i,self_mem ..⟩,stable_piece w i,fun P h j hj l hl pj => ?_⟩
  apply (mem_piece ..).mp hl P h
  by_contra hn
  exact (mem_piece ..).mp hj (fun a => ¬ P a) (fun e a => not_congr (h e a)) hn pj

theorem piece_eq {w : Wiring D m} {S : Finset (Fin m)} (h : Block w S)
    {i : Fin m} (hi : i ∈ S) : piece w i = S := by
  ext j
  exact (mem_piece w i j).trans ⟨fun hh => hh _ h.2.1 hi,
    fun hj P hp => h.2.2 P hp i hi j hj⟩

theorem sum_block (w : Wiring D m) :
    (∑ S : Finset (Fin m), if Block w S then (S.card:ℝ) else 0) = m := by
  have h (S : Finset (Fin m)) :
      (if Block w S then (S.card:ℝ) else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i => piece w i = S), (1:ℝ) := by
    by_cases hS : Block w S
    · have e : Finset.univ.filter (fun i => piece w i = S) = S := by
        ext i
        rw [Finset.mem_filter_univ]
        exact ⟨fun he => he ▸ self_mem w i, fun hi => piece_eq hS hi⟩
      simp [hS,e]
    have e : Finset.univ.filter (fun i => piece w i = S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hS (((Finset.mem_filter.mp hi).2 : piece w i = S) ▸ piece_block w i)
    simp [hS,e]
  simp_rw [h]
  rw [Finset.sum_fiberwise]
  simp

variable {S : Finset (Fin m)} (l : Fin d ≃ S) (r : Fin k ≃ {i // i ∉ S})

def glue : Fin d ⊕ Fin k ≃ Fin m :=
  (l.sumCongr r).trans (Equiv.sumCompl (· ∈ S))

def join (u : Wiring D d) (v : Wiring D k) : Wiring D m :=
  fun e => ((glue l r).symm.trans ((u e).sumCongr (v e))).trans (glue l r)

@[simp] theorem join_left (u : Wiring D d) (v : Wiring D k) (e : D) (i : Fin d) :
    join l r u v e (l i) = l (u e i) := by
  change join l r u v e (glue l r (.inl i)) = glue l r (.inl (u e i))
  simp [join]

@[simp] theorem join_right (u : Wiring D d) (v : Wiring D k) (e : D) (i : Fin k) :
    join l r u v e (r i) = r (v e i) := by
  change join l r u v e (glue l r (.inr i)) = glue l r (.inr (v e i))
  simp [join]

theorem join_inj {u u' : Wiring D d} {v v' : Wiring D k}
    (h : join l r u v = join l r u' v') : u = u' ∧ v = v' := by
  constructor
  · funext e
    apply Equiv.ext
    intro i
    apply l.injective
    apply Subtype.ext
    rw [← join_left l r u v,h,join_left]
  funext e
  apply Equiv.ext
  intro i
  apply r.injective
  apply Subtype.ext
  rw [← join_right l r u v,h,join_right]

theorem covers (i : Fin m) : (∃ j, (l j).val = i) ∨ (∃ j, (r j).val = i) := by
  obtain ⟨j|j,hj⟩ := (glue l r).surjective i
  · exact .inl ⟨j,hj⟩
  · exact .inr ⟨j,hj⟩

theorem decompose {w : Wiring D m} (h : Stable w (· ∈ S)) :
    ∃ u v, join l r u v = w := by
  let u : Wiring D d := fun e => (l.trans ((w e).subtypePerm (h e))).trans l.symm
  let v : Wiring D k := fun e =>
    (r.trans ((w e).subtypePerm (fun i => not_congr (h e i)))).trans r.symm
  refine ⟨u,v,?_⟩
  funext e
  apply Equiv.ext
  intro i
  rcases covers l r i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [join_left]
    simp [u]
  rw [join_right]
  simp [v]

theorem block_join (u : Wiring D d) (v : Wiring D k) :
    Block (join l r u v) S ↔ Single u := by
  constructor
  · rintro ⟨⟨x,hx⟩,_,tr⟩
    obtain ⟨a,_⟩ := l.surjective ⟨x,hx⟩
    refine ⟨Nat.zero_lt_of_lt a.isLt,fun P h i j hi => ?_⟩
    let Q := fun z => ∃ b, (l b).val = z ∧ P b
    have leq (b) : Q (l b).val ↔ P b := by
      refine ⟨?_,fun hb => ⟨b,rfl,hb⟩⟩
      rintro ⟨c,hc,hc'⟩
      exact (l.injective (Subtype.ext hc) : c = b) ▸ hc'
    have req (b) : ¬ Q (r b).val := by
      rintro ⟨c,hc,_⟩
      exact (r b).property (hc ▸ (l c).property)
    have st : Stable (join l r u v) Q := by
      intro e b
      rcases covers l r b with ⟨c,rfl⟩|⟨c,rfl⟩
      · rw [join_left,leq,leq,h e c]
      rw [join_right]
      exact iff_of_false (req _) (req _)
    exact (leq j).mp (tr Q st _ (l i).property _ (l j).property ((leq i).mpr hi))
  rintro ⟨hd,tr⟩
  refine ⟨⟨_,(l ⟨0,hd⟩).property⟩,?_,?_⟩
  · intro e i
    rcases covers l r i with ⟨c,rfl⟩|⟨c,rfl⟩
    · rw [join_left]
      exact iff_of_true (l _).property (l c).property
    rw [join_right]
    exact iff_of_false (r _).property (r c).property
  intro P hp i hi j hj
  obtain ⟨a,ha⟩ := l.surjective ⟨i,hi⟩
  obtain ⟨b,hb⟩ := l.surjective ⟨j,hj⟩
  have ha' : (l a).val = i := congrArg Subtype.val ha
  have hb' : (l b).val = j := congrArg Subtype.val hb
  rw [← ha',← hb']
  apply tr (fun x => P (l x).val) _ a b
  intro e c
  dsimp only
  rw [← join_left l r u v]
  exact hp e _

end IsingGraphCovers.Orbits
