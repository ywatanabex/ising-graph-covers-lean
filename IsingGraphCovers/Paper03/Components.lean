module
public import IsingGraphCovers.Paper03.Cover
public import IsingGraphCovers.Paper01.OrbitSpin
public import IsingGraphCovers.Paper01.Conjugate

/-! Polynomial factorization on all aligned wirings of rank one. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Equiv Perm Finset Faces Residual Orbits Polynomial Filter Topology
open scoped Classical
variable {m d k : ℕ} {S : Finset (Fin m)} (l : Fin d ≃ S) (r : Fin k ≃ {i // i ∉ S})

def block (u : Perm (Fin d)) (v : Perm (Fin k)) : Perm (Fin m) :=
  Orbits.join l r (fun _ : Unit => u) (fun _ => v) ()

theorem block_parts (u : Perm (Fin d)) (v : Perm (Fin k)) :
    (block l r u v).partition.parts = u.partition.parts + v.partition.parts := by
  have b : block l r u v = u.extendDomain l * v.extendDomain r := by
    apply Equiv.ext
    intro i
    rcases covers l r i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [block,join_left,Perm.mul_apply,extendDomain_apply_not_subtype _ r
        (not_not.mpr (l j).2),extendDomain_apply_image]
    · rw [block,join_right,Perm.mul_apply,extendDomain_apply_image,
        extendDomain_apply_not_subtype _ l (r (v j)).2]
  have dis : (u.extendDomain l).Disjoint (v.extendDomain r) := by
    intro i
    by_cases h : i ∈ S
    · exact Or.inr (extendDomain_apply_not_subtype _ _ (not_not.mpr h))
    exact Or.inl (extendDomain_apply_not_subtype _ _ h)
  have a := u.sum_cycleType
  have c := v.sum_cycleType
  have h := size_eq l r
  have h1 := u.supportFinset.card_le_univ
  have h2 := v.supportFinset.card_le_univ
  simp only [Fintype.card_fin] at h1 h2
  simp only [parts_partition,← sum_cycleType,b,dis.cycleType_mul,
    cycleType_extendDomain,Multiset.sum_add,Fintype.card_fin]
  rw [show m - (u.cycleType.sum + v.cycleType.sum) = (d-u.cycleType.sum)+(k-v.cycleType.sum)
      by omega,Multiset.replicate_add]
  ac_rfl

def singleCycle (j : ℕ) : Perm (Fin j) :=
  (shape_onto j (Nat.Partition.indiscrete j)).choose

theorem single_parts (j : ℕ) (hj : 0 < j) : (singleCycle j).partition.parts = {j} := by
  have h := congrArg Nat.Partition.parts (shape_onto j (Nat.Partition.indiscrete j)).choose_spec
  exact h.trans (Nat.Partition.indiscrete_parts hj.ne')

variable {V E : Type} {G : Graph V E} (T : RootedTree G)
variable [Fintype V] [Fintype E] [DecidableEq V] (J : E → ℝ)

def poly (σ : Perm (Fin m)) :=
  (G.lift (liftTuple T (fun _ => σ))).activity (fun e => J e.1)

theorem eval_poly (σ : Perm (Fin m)) (h : ℝ) :
    (poly T J σ).eval (Real.exp (2*h) : ℂ) =
      ((Real.exp (m * ((Fintype.card V:ℝ) * h - ∑ e, J e)) *
        G.coverZ J (fun _ => h) (liftTuple T (fun _ => σ)) : ℝ) : ℂ) := by
  rw [poly,Graph.eval_activity,Fintype.sum_prod_type]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  rw [show (↑(Fintype.card V):ℝ) * m * h - m * (∑ e, J e) =
      m * ((Fintype.card V:ℝ) * h - ∑ e, J e) by ring]
  rfl

private theorem poly_ext (P Q : ℂ[X])
    (h : ∀ t : ℝ, P.eval (Real.exp (2*t) : ℂ) = Q.eval (Real.exp (2*t) : ℂ)) : P = Q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun t : ℝ => (Real.exp (2*t) : ℂ)) ?_).mono
  · rintro _ ⟨t,rfl⟩
    exact h t
  intro a b hab
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    (Real.exp_injective (Complex.ofReal_injective hab))

theorem block_poly (u : Perm (Fin d)) (v : Perm (Fin k)) :
    poly T J (block l r u v) = poly T J u * poly T J v := by
  apply poly_ext
  intro h
  rw [eval_mul,eval_poly,eval_poly,eval_poly]
  have eq : (fun _ : Chord T => block l r u v) =
      Orbits.join l r (fun _ => u) (fun _ => v) := rfl
  rw [eq,lift_join,pairZ,← Complex.ofReal_mul]
  have e : (m:ℝ) = d + (k:ℝ) := by exact_mod_cast size_eq l r
  rw [e,add_mul,Real.exp_add]
  exact congrArg Complex.ofReal (mul_mul_mul_comm ..)

private theorem build (s : Multiset ℕ) (hs : ∀ j ∈ s, 0 < j) {n : ℕ} (hn : s.sum = n) :
    ∃ σ : Perm (Fin n), σ.partition.parts = s ∧
      poly T J σ = (s.map (fun j => poly T J (singleCycle j))).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.sum_zero] at hn
    subst n
    refine ⟨1,by rw [parts_partition]; simp,?_⟩
    apply poly_ext
    intro h
    rw [eval_poly,empty_Z]
    simp
  | @cons j s ih =>
    have h : n = j + s.sum := by simpa using hn.symm
    obtain ⟨v,hv,pv⟩ := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi)) rfl
    obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq
      (s := (univ : Finset (Fin n))) (n := j) (by simp; omega)
    let a : Fin j ≃ A := (Fintype.equivFinOfCardEq (by simp [ha])).symm
    let b : Fin s.sum ≃ {i // i ∉ A} :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,ha]
        omega)).symm
    refine ⟨block a b (singleCycle j) v,?_,?_⟩
    · rw [block_parts,hv,single_parts j (hs _ (by simp)),Multiset.singleton_add]
    rw [block_poly,pv,Multiset.map_cons,Multiset.prod_cons]

theorem factor (σ : Perm (Fin m)) :
    poly T J σ = pieces (shape σ) (fun j => poly T J (singleCycle j)) := by
  obtain ⟨τ,ht,hp⟩ := build T J (shape σ).parts (fun _ hj => (shape σ).parts_pos hj)
    (shape σ).parts_sum
  have eq : IsConj τ σ := partition_eq_of_isConj.mpr (Nat.Partition.ext ht)
  obtain ⟨g,hg⟩ := isConj_iff.mp eq
  rw [prod_multiset_map_count] at hp
  apply Eq.trans _ hp
  apply poly_ext
  intro t
  rw [eval_poly,eval_poly,← hg]
  have ex : (fun _ : Chord T => g * τ * g⁻¹) = rename g (fun _ => τ) := rfl
  rw [ex,rename_lift,Graph.coverZ_relabel]

/-- Component zero measures in arbitrary real test coordinates. -/
def tests {ι : Type} (f : ι → ℂ → ℝ) (j : ℕ) (i : ι) :=
  rootsTest (poly T J (singleCycle j)) (Fintype.card V*j) (f i)

/-- Theorem A in test coordinates. The analytic input is convergence
on the connected cyclic covers. All cycle probabilities, the polynomial
factorization, compactness and the open and closed bounds are conclusions. -/
theorem theoremA [DecidableEq E] (hc : G.support.Connected) (hr : G.cycleRank = 1)
    {ι : Type} (f : ι → ℂ → ℝ) {b : ι → ℝ} (hv : Tendsto (tests T J f) atTop (𝓝 b)) :
    LDP (mixture (tests T J f) b) ∧
    ∀ (n : ℕ), 0 < n → ∀ U : Set (ι → ℝ),
      mean univ (fun w : Wiring E n => if (fun i => fieldTest G J w (f i)) ∈ U then 1 else 0) =
        prob n (mixture (tests T J f) b) U :=
  ⟨rank_one hv,fun _ hn => wiring_probability T hc hr J _ hn (factor T J) f b⟩

end IsingGraphCovers.Cycles
