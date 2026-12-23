module
public import IsingGraphCovers.Paper04.Endpoint

/-! Exact weights for the number of sheets left outside tetrahedral components. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Finset Filter Ensemble Residual Faces
open scoped Classical Topology
variable {J : ℝ} {n h : ℕ}

def missing (n : ℕ) (w : Wiring E (n+1)) := n+1 - base.sheetCount w
def layer (n h : ℕ) := univ.filter fun w => missing n w = h
def complete (n : ℕ) := layer n 0
def mass (J : ℝ) (n : ℕ) (q : ℝ) := (covers J n).eventMass q (complete n)
def rest (J : ℝ) (h : ℕ) (q : ℝ) := base.residualMoment (couplings J) 0 (P J) h q

theorem missing_le (w : Wiring E (n+1)) : missing n w ≤ n+1 := Nat.sub_le ..

theorem complete_iff (w : Wiring E (n+1)) :
    w ∈ complete n ↔ base.sheetCount w = n+1 := by
  have bd : base.sheetCount w ≤ n+1 := by
    have h := (div_le_iff₀ (size_pos n)).mp (Graph.fraction_mem (tree 0) n w).2
    rw [one_mul,size] at h
    exact_mod_cast h
  rw [complete,layer,Finset.mem_filter, and_iff_right (mem_univ _),missing]
  omega

/-- Every edge preserves the sheet labels after a change of labels at each
vertex. Equivalently, the lift is a disjoint union of copies of the base. -/
theorem complete_iff_trivial (w : Wiring E (n+1)) :
    w ∈ complete n ↔ ∃ g : V → Equiv.Perm (Fin (n+1)), w = base.relabel (fun _ => 1) g := by
  let T := tree 0
  have id_lift : liftTuple T (fun _ : Chord T => (1 : Equiv.Perm (Fin (n+1)))) =
      (fun _ => 1) := by funext e; simp [liftTuple,RootedTree.alignedEquiv]
  rw [complete_iff]
  constructor
  · let eqv : Wiring E (n+1) ≃ Wiring (Chord T) (n+1) × T.Potential (n+1) :=
      T.alignEquiv.trans (T.alignedEquiv.prodCongr (Equiv.refl _))
    obtain ⟨⟨t,g⟩,rfl⟩ := eqv.symm.surjective w
    intro count
    change base.sheetCount (base.relabel (liftTuple T t) g.val) = n+1 at count
    rw [Graph.sheet_relabel,Graph.sheet_tuple] at count
    have all : fixed t = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,count])
    have eq : t = fun _ => 1 := by
      funext e
      exact Equiv.ext fun i => (mem_fixed t i).mp (by rw [all]; exact mem_univ i) e
    refine ⟨g.val,?_⟩
    change base.relabel (liftTuple T t) g.val = _
    rw [eq,id_lift]
  rintro ⟨g,rfl⟩
  rw [Graph.sheet_relabel,← id_lift,Graph.sheet_tuple]
  simp [fixed]

private theorem sum_fixed {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} (hh : h ≤ M)
    (f : Wiring D M → ℝ) (g : Wiring D h → ℝ)
    (hf : ∀ (S : Finset (Fin M)), S.card = M-h →
      ∀ e : Fin h ≃ {i // i ∉ S}, ∀ t, f (extend e t) = g t) :
    ∑ w : Wiring D M with M - (fixed w).card = h, f w =
      M.choose h * ∑ t ∈ free D h, g t := by
  let U := univ.filter fun S : Finset (Fin M) => S.card = M-h
  have hu : U.card = M.choose h := by
    unfold U
    rw [← Fintype.card_subtype,Fintype.card_finset_len,Fintype.card_fin,Nat.choose_symm hh]
  have sub (w : Wiring D M) (hw : w ∈ univ.filter fun w => M - (fixed w).card = h) :
      fixed w ∈ U := by
    have b : (fixed w).card ≤ M := by simpa using (fixed w).card_le_univ
    exact mem_filter.mpr ⟨mem_univ _,by have := (mem_filter.mp hw).2; omega⟩
  rw [← sum_fiberwise_of_maps_to sub,← hu,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS => ?_
  have hs := (mem_filter.mp hS).2
  let e : Fin h ≃ {i // i ∉ S} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,hs]; omega)).symm
  symm
  refine sum_bij (fun t _ => extend e t) ?_ (fun _ _ _ _ u => ext_inj _ u) ?_
    (fun t _ => (hf S hs e t).symm)
  · intro t ht
    have eq := (exact_set e t).mpr ht
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [eq,hs]; omega⟩,eq⟩
  intro w hw
  have he := (mem_filter.mp hw).2
  obtain ⟨t,rfl⟩ := ext_surj e w (fun i hi => (mem_fixed ..).mp (he.symm ▸ hi))
  exact ⟨t,(exact_set ..).mp he,rfl⟩

def prefactor (J : ℝ) (n : ℕ) (q : ℝ) :=
  denom 6 (n+1) / denom 3 (n+1) *
    (exp (q * (size n * log (base.Z (couplings J) 0))) / (covers J n).total q)

theorem Law.layer_formula (H : Law J) (q : ℝ) (hh : h ≤ n+1) :
    (covers J n).eventMass q (layer n h) =
      prefactor J n q * ((n+1).choose h * denom 3 h *
        (exp (-q * (gain J*h)) * rest J h q)) := by
  let T := tree 0
  let A := covers J n
  let f := fun w => if missing n w = h then A.prob q w else 0
  let c := exp (q * (size n * log (base.Z (couplings J) 0))) / A.total q
  let W := fun t : Wiring (Chord T) h =>
    exp (q * base.gain (couplings J) 0 (P J) (liftTuple T t))
  have align := align_invariant T f (by
    intro w g
    simp only [f,missing,Graph.sheet_relabel,A,prob,Ensemble.weight,Graph.allCovers,
      Graph.coverZ_relabel])
  have eq := sum_fixed hh (fun t => A.prob q (liftTuple T t))
    (fun t => c * (exp (-q * (gain J*h)) * W t)) (by
      intro S hs e t
      change exp (q * log (base.coverZ (couplings J) 0 (liftTuple T (extend e t)))) / A.total q = _
      unfold c W Graph.gain
      rw [lift_extend,split_Z,log_mul (pow_ne_zero _ (base.Z_pos ..).ne')
        (base.coverZ_pos ..).ne',log_pow,div_mul_eq_mul_div,← exp_add,← exp_add]
      congr 2
      have card : (S.card:ℝ) + (h:ℝ) = size n := by
        unfold size; exact_mod_cast (show S.card + h = n+1 by omega)
      rw [← H.cost,Graph.excess,← card]
      ring)
  have hr : Fintype.card (Chord T) = 3 := (chords T conn).trans rank
  have rr : rest J h q = (∑ t ∈ free (Chord T) h, W t) / denom 3 h := by
    rw [rest,Graph.residual_aligned T,Residual.mean,hr]
    rfl
  have cardE : Fintype.card E = 6 := Fintype.card_fin _
  have a : (covers J n).eventMass q (layer n h) / denom 6 (n+1) =
      (∑ t : Wiring (Chord T) (n+1) with n+1 - (fixed t).card = h,
        A.prob q (liftTuple T t)) / denom 3 (n+1) := by
    simp only [Residual.mean,hr,cardE,f,missing,Graph.sheet_tuple] at align
    rw [eventMass,layer,sum_filter,sum_filter]
    exact align
  rw [eq,← mul_sum,← mul_sum] at a
  rw [(div_eq_iff (denom_pos 6 (n+1)).ne').mp a,rr]
  change _ = denom 6 (n+1) / denom 3 (n+1) * c * _
  have h₃ := denom_pos 3 h
  have h₄ := denom_pos 3 (n+1)
  field_simp


theorem Law.mass_eq (H : Law J) (n : ℕ) (q : ℝ) : mass J n q = prefactor J n q := by
  rw [mass,complete,H.layer_formula q (Nat.zero_le _),rest,Graph.residual_zero]
  simp [denom]

theorem Law.mass_zero (H : Law J) (n : ℕ) : mass J n 0 = 1 / denom 3 (n+1) := by
  rw [H.mass_eq,prefactor]
  have h : (covers J n).total 0 = denom 6 (n+1) := by
    simp [Ensemble.total,Ensemble.weight,Fintype.card_perm,denom]
  rw [h,zero_mul,exp_zero]
  have a := denom_pos 6 (n+1)
  field_simp

theorem Law.mass_pos (H : Law J) (n : ℕ) (q : ℝ) : 0 < mass J n q := by
  rw [H.mass_eq,prefactor]
  exact mul_pos (div_pos (denom_pos ..) (denom_pos ..))
    (div_pos (exp_pos _) ((covers J n).total_pos _))

end IsingGraphCovers.Tetrahedron
