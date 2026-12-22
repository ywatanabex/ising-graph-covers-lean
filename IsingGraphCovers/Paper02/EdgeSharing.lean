module
public import IsingGraphCovers.Paper02.PackingBound
public import IsingGraphCovers.Paper02.Girth
public import IsingGraphCovers.Paper02.TwoChords

/-! Part II, Theorem B. The exact first-transition test on a general
connected base. Girth means that a shortest circuit exists and every
smaller nonempty set has a leaf. The circuits need no common tree. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Finset CycleLift Orbits Faces Residual Filter Hidden
open scoped Classical Topology

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {A : Finset E} {g : ℕ} {J : ℝ}

/-- A single circuit can be made fundamental at any rank. A free chord
remains available for transitivity when the rank is at least two. -/
theorem one_circuit_bound (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (ha : A ∈ shortest G g) (h : Small E g J) :
    sigma G (fun _ => J) 0 (P G J) ≤ 1/cycleGain g J := by
  obtain ⟨c,ea⟩ := mem_filter.mp ha
  obtain ⟨ne,ev,min⟩ := (mem_filter.mp c).2
  obtain ⟨a,aa⟩ := ne
  have ind : IndependentEdges G (A.erase a) := by
    intro B sub b e
    exact notMem_erase _ _ (sub (min B (sub.trans (erase_subset ..)) b e aa))
  obtain ⟨U,hU⟩ := extend_to_tree hc hr ind
  let K := univ.filter fun d : Chord U => d.val = a
  have hk : K.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  let S := ({∅,A} : Finset (Finset E))
  have he : ∀ D ∈ S, IsEven G D := by
    intro D hd
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · intro v; simp [degree]
    exact ev
  have hs : ∀ D ∈ S, ∀ d : Chord U, d.val ∈ D → d ∈ K := by
    intro D hd d hd'
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl
    · simp at hd'
    apply mem_filter.mpr
    exact ⟨mem_univ _,by_contra fun n => d.property (hU _ (mem_erase.mpr ⟨n,hd'⟩))⟩
  have eq : (∑ D ∈ S, tanh J^D.card) = 1+tanh J^g := by
    simp [S,(ne_empty_of_mem aa).symm,ea]
  have bd := free_threshold hc hr U h K (lt_of_le_of_lt hk hr) S he hs
    (by rw [eq]; exact lt_add_of_pos_right _ (pow_pos h.pos _))
  rw [eq] at bd
  exact bd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) h.gain_pos.le)

def Sharing (G : Graph V E) (g : ℕ) : Prop :=
  ∃ A ∈ shortest G g, ∃ B ∈ shortest G g, A ≠ B ∧ (A ∩ B).Nonempty

theorem edge_sharing (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    let g := girth G
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      let τ := tau G (fun _ => J) 0 (P G J)
      let σ := sigma G (fun _ => J) 0 (P G J)
      let a := cycleGain g J
      (τ < 1/a ↔ Sharing G g) ∧
      (¬Sharing G g → τ = σ ∧ σ = 1/a) ∧
      ∀ A ∈ shortest G g, ∀ B ∈ shortest G g, A ≠ B → (A ∩ B).Nonempty →
        let b := pairGain g (A ∩ B).card J
        τ ≤ 2/b ∧ 2/b < 1/a ∧ (2 < G.cycleRank → σ ≤ 2/b) := by
  intro g
  have hg : ForestBelow G g := below_girth hc hr
  obtain ⟨A,hA⟩ := has_shortest hc hr
  have gp : 1 ≤ g := by
    have h := (mem_filter.mp (mem_filter.mp hA).1).2
    exact (card_pos.mpr h.1).trans_eq (mem_filter.mp hA).2
  obtain ⟨j,hj,L⟩ := small_interval_with E g (2*(g+1:ℝ)^2) (by nlinarith [Nat.cast_nonneg (α := ℝ) g])
  refine ⟨j,hj,?_⟩
  intro J hJ τ σ a
  obtain ⟨h,sm⟩ := L J hJ
  have law : LeadingLaw G (fun _ => J) 0 (P G J) :=
    leading_warm hc hr h.pos.le h.half (fun _ => h.pos) (fun _ => le_rfl)
      (by simpa using h.bethe)
  have top := one_circuit_bound hc hr hA h
  have equal (neg : ¬ Sharing G g) : τ = σ ∧ σ = 1/a := by
    have sep : Separated G g := by
      intro C c D d e u v
      exact by_contra fun ne => neg ⟨C,c,D,d,ne,e,mem_inter.mpr ⟨u,v⟩⟩
    have lim := sep.flat hg gp hc hr h sm
    have lo : 1/a ≤ τ := by
      have bd : BddAbove {s | 0 ≤ s ∧
          limsup (G.leading (fun _ => J) 0 (P G J) s) atTop = 0} := by
        by_contra un
        have eq : τ = 0 := Real.sSup_of_not_bddAbove un
        exact law.1.ne' eq
      exact le_csSup bd ⟨(one_div_pos.mpr h.gain_pos).le,lim.limsup_eq⟩
    exact ⟨le_antisymm law.2.1 (top.trans lo),le_antisymm top (lo.trans law.2.1)⟩
  refine ⟨⟨?_,?_⟩,equal,fun _ c _ d ne hi => shared_early hc hr hg c d ne hi h⟩
  · intro lt
    exact by_contra fun n => lt.ne ((equal n).1.trans (equal n).2)
  rintro ⟨C,c,D,d,ne,hi⟩
  have b := shared_early hc hr hg c d ne hi h
  exact b.1.trans_lt b.2.1

end IsingGraphCovers.Circuit
