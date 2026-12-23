module
public import IsingGraphCovers.Paper02.Conditioning
public import IsingGraphCovers.Paper04.Thresholds
public import IsingGraphCovers.Paper01.SheetLDP
public import IsingGraphCovers.Paper01.TheoremA

/-! Four equally weighted stars certify the propagation inequality on every
section-free lift of the tetrahedron. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Circuit CycleLift Hidden Faces Finset Real

def base : Graph (Fin 4) (Fin 6) where
  src := ![0,0,0,1,1,2]
  dst := ![1,2,3,2,3,3]
  loopless := by decide

def tree (c : Fin 4) : RootedTree base where
  root := c
  depth := fun v => if v = c then 0 else 1
  edge := ![![0,0,1,2],![0,0,3,4],![1,3,0,5],![2,4,5,0]] c
  depth_eq_zero := by simp
  parent_edge := by revert c; decide

theorem conn : base.support.Connected := Triangles.star_connected (tree 0) (by decide)
theorem rank : base.cycleRank = 3 := by
  rw [Graph.cycleRank,Graph.components,SimpleGraph.card_connectedComponent_eq_one_iff.mpr conn]
  decide

def stars : Finset (Finset (Fin 6)) :=
  {{0,1,2},{0,3,4},{1,3,5},{2,4,5}}

def faces : Finset (Finset (Fin 6)) :=
  {{0,1,3},{0,2,4},{1,2,5},{3,4,5}}

set_option maxHeartbeats 4000000 in
theorem triangles : shortest base 3 = faces := by
  ext C
  simp only [shortest,circuits,mem_filter,mem_univ,true_and]
  revert C
  unfold IsCircuit
  decide

set_option maxHeartbeats 4000000 in
theorem girth : ForestBelow base 3 := by unfold ForestBelow Leaf; decide

private theorem sum_gas {E V : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (S : Finset (Finset E)) (h : ∀ A, IsEven G A ↔ A ∈ S) (t : ℝ) :
    gas G t = ∑ A ∈ S, t^A.card := by
  unfold gas
  congr 1
  ext A
  simp [h]

set_option maxHeartbeats 4000000 in
theorem gas_exact (t : ℝ) : gas base t = 1 + 4*t^3 + 3*t^4 := by
  let A : Finset (Finset (Fin 6)) := {∅,{0,1,3},{0,2,4},{1,2,5},{3,4,5},
    {0,2,3,5},{0,1,4,5},{1,2,3,4}}
  rw [sum_gas base A (by decide)]
  unfold A
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  norm_num [show ({0,1,3} : Finset (Fin 6)).card = 3 by decide,
    show ({0,2,4} : Finset (Fin 6)).card = 3 by decide,
    show ({1,2,5} : Finset (Fin 6)).card = 3 by decide,
    show ({3,4,5} : Finset (Fin 6)).card = 3 by decide,
    show ({0,2,3,5} : Finset (Fin 6)).card = 4 by decide,
    show ({0,1,4,5} : Finset (Fin 6)).card = 4 by decide,
    show ({1,2,3,4} : Finset (Fin 6)).card = 4 by decide]
  ring

theorem excess {J : ℝ} (h : Small (Fin 6) 3 J) :
    base.excess (fun _ => J) 0 (Bethe.pressure base 0 (fun _ => J)) = aK4 (tanh J) := by
  have := h.pos
  rw [Graph.excess, Bethe.tree_eq _ h.pos.le h.bethe, factor,gas_exact,
    log_mul (exp_pos _).ne' (by positivity), log_exp,add_sub_cancel_left]
  rfl

variable {m : ℕ} (w : Wiring (Fin 6) m)

theorem gauges : ∃ l : Finset (Fin 6) → Fin 4 → Equiv.Perm (Fin m),
    ∀ T ∈ stars, ∀ e ∈ T, ∀ i, l T (base.src e) i = l T (base.dst e) (w e i) := by
  have trees : ∀ T ∈ stars, ∃ c, ∀ e ∈ T, ∃ v, v ≠ (tree c).root ∧ (tree c).edge v = e := by decide
  have aux (T) : ∃ l : Fin 4 → Equiv.Perm (Fin m), T ∈ stars →
      ∀ e ∈ T, ∀ i, l (base.src e) i = l (base.dst e) (w e i) := by
    by_cases ht : T ∈ stars
    · obtain ⟨c,hc⟩ := trees T ht
      obtain ⟨φ,h⟩ := (tree c).exists_compatible w
      refine ⟨fun v => (φ v).symm,fun _ e he i => ?_⟩
      obtain ⟨v,hv,rfl⟩ := hc e he
      dsimp only
      rw [h v hv,Equiv.eq_symm_apply,Equiv.Perm.mul_apply,Equiv.apply_symm_apply]
    exact ⟨fun _ => 1,fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice aux

/-- The three edges of a triangle and the opposite star exhaust the base.
Agreement in this fourth gauge would give a section. -/
theorem escape (hn : ¬ base.HasSheet w)
    {l : Finset (Fin 6) → Fin 4 → Equiv.Perm (Fin m)}
    (hl : ∀ T ∈ stars, ∀ e ∈ T, ∀ i, l T (base.src e) i = l T (base.dst e) (w e i))
    (C) (hc : C ∈ shortest (base.lift w) 3) :
    ∃ T ∈ stars, ¬ C ⊆ same base w (l T) := by
  classical
  have opp : ∀ D ∈ faces, ∃ T ∈ stars, ∀ e, e ∉ T → e ∈ D := by decide
  obtain ⟨T,ht,cov⟩ := opp _ (triangles ▸ (projected girth hc).1 :
    C.image Prod.fst ∈ faces)
  refine ⟨T,ht,fun he => ?_⟩
  obtain ⟨_,_,i,hi⟩ := single_projection (l := l T) (mem_filter.mp (mem_filter.mp hc).1).2
    (fun a ha => (mem_filter.mp (he ha)).2)
  apply hn
  refine ⟨fun v => (l T v).symm i,fun e => ?_⟩
  by_cases h : e ∈ T
  · rw [Equiv.eq_symm_apply,← hl T ht e h,Equiv.apply_symm_apply]
  exact hi _ (cov _ h)

set_option maxHeartbeats 4000000 in
theorem balance : TreeBalance base 3 := by
  have ns : stars.card = 4 := by decide
  have nf : (shortest base 3).card = 4 := by rw [triangles]; decide
  refine ⟨girth,by decide,by omega,1/4,stars,fun _ => 1/4,by norm_num,?_,
    fun _ _ => by norm_num,?_,?_,?_⟩
  · norm_num [ns]
  · unfold Forest Leaf; decide
  · intro C hc
    have count : ∀ C ∈ faces, (stars.filter fun T => (C \ T).card = 1).card = 3 := by decide
    rw [← sum_filter,sum_const,count _ (triangles ▸ hc),rank,nf]
    norm_num
  · intro n u hn
    obtain ⟨l,hl⟩ := gauges u
    refine ⟨l,hl,?_⟩
    let B := shortest (base.lift u) 3
    let D := fun T => B.filter fun C => ¬ C ⊆ same base u (l T)
    have sub : B ⊆ stars.biUnion D := by
      intro C hc
      obtain ⟨T,ht,ht'⟩ := escape u hn hl C hc
      exact mem_biUnion.mpr ⟨T,ht,mem_filter.mpr ⟨hc,ht'⟩⟩
    have h := (card_le_card sub).trans (card_biUnion_le)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

end IsingGraphCovers.Tetrahedron
