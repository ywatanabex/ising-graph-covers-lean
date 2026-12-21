module
public import IsingGraphCovers.Paper01.Circuit

/-! Finite zero-field loop gas. Bounds follow by decomposing every even set
into edge-disjoint circuits, choosing just one decomposition per set. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open Finset CycleLift
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E)

omit [Fintype E] in
private theorem diff_even {A B : Finset E} (h : B ⊆ A)
    (ha : IsEven G A) (hb : IsEven G B) : IsEven G (A \ B) := by
  intro x
  have split (p : E → Prop) [DecidablePred p] :
      ((A \ B).filter p).card + (B.filter p).card = (A.filter p).card := by
    rw [show (A \ B).filter p = A.filter p \ B.filter p by
      ext; simp; tauto]
    exact card_sdiff_add_card_eq_card (Finset.filter_subset_filter p h)
  have eq : degree G A x = degree G (A \ B) x + degree G B x := by
    unfold degree
    rw [← split (fun e => G.src e = x),← split (fun e => G.dst e = x)]
    omega
  have a := ha x
  rw [eq,Nat.even_add] at a
  exact a.mpr (hb x)

theorem decompose (A : Finset E) (ha : IsEven G A) :
    ∃ P ⊆ circuits G, P.biUnion id = A ∧ ∑ C ∈ P, C.card = A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A = ∅
    · exact ⟨∅,by simp [he]⟩
    have hne : (A.powerset.filter (fun C => C.Nonempty ∧ IsEven G C)).Nonempty :=
      ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),
        Finset.ne_empty_iff_nonempty.mp he,ha⟩⟩
    obtain ⟨B,hB,minB⟩ := Finset.exists_min_image _ Finset.card hne
    obtain ⟨sub,hb,ev⟩ := mem_filter.mp hB
    have sb := mem_powerset.mp sub
    have cb : B ∈ circuits G := by
      refine mem_filter.mpr ⟨mem_univ _,hb,ev,fun T hT hn ht => ?_⟩
      have bd := minB T (mem_filter.mpr ⟨mem_powerset.mpr (hT.trans sb),hn,ht⟩)
      exact (Finset.eq_of_subset_of_card_le hT bd).symm.subset
    obtain ⟨b,bb⟩ := hb
    have lt : A \ B ⊂ A :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (sb bb))).2 bb⟩
    obtain ⟨P,hp,hu,hs⟩ := ih _ lt (diff_even G sb ha ev)
    have bn : B ∉ P := by
      intro hin
      have h : b ∈ P.biUnion id := mem_biUnion.mpr ⟨B,hin,bb⟩
      rw [hu] at h
      exact (mem_sdiff.mp h).2 bb
    refine ⟨insert B P,Finset.insert_subset cb hp,?_,?_⟩
    · rw [Finset.biUnion_insert,hu,id_eq,Finset.union_sdiff_of_subset sb]
    rw [sum_insert bn,hs,add_comm,card_sdiff_add_card_eq_card sb]

def gas (t : ℝ) :=
  ∑ A ∈ univ.filter (IsEven G), t ^ A.card

theorem upper {t : ℝ} (ht : 0 ≤ t) :
    gas G t ≤ exp (∑ C ∈ circuits G, t ^ C.card) := by
  choose! P hp hu hs using decompose G
  calc
    _ ≤ ∑ U ∈ (circuits G).powerset, ∏ C ∈ U, t ^ C.card := by
      refine Finset.sum_le_sum_of_injOn P ?_ ?_ ?_ (fun A _ _ => by positivity)
      · intro A ha B hb h
        exact (hu A (mem_filter.mp ha).2).symm.trans
          ((congrArg (fun u : Finset (Finset E) => u.biUnion id) h).trans
            (hu B (mem_filter.mp hb).2))
      · intro U h
        obtain ⟨A,ha,rfl⟩ := mem_image.mp h
        exact mem_powerset.mpr (hp A (mem_filter.mp ha).2)
      intro A ha
      rw [Finset.prod_pow_eq_pow_sum,hs A (mem_filter.mp ha).2]
    _ = ∏ C ∈ circuits G, (1 + t ^ C.card) := (prod_one_add _).symm
    _ ≤ _ := by
      rw [Real.exp_sum]
      gcongr with C
      simpa only [add_comm] using add_one_le_exp (t^C.card)

def shortest (g : ℕ) := (circuits G).filter fun C => C.card = g

theorem lower {t : ℝ} (ht : 0 ≤ t) (g : ℕ) :
    1 + (shortest G g).card * (t:ℝ)^g ≤ gas G t := by
  have he : (∅ : Finset E) ∉ shortest G g := by simp [shortest,circuits,IsCircuit]
  have sub : insert ∅ (shortest G g) ⊆ univ.filter (IsEven G) := by
    apply Finset.insert_subset
    · simp [IsEven,degree]
    intro C h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp h).1).2.2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun A => t^A.card)
    sub (fun _ _ _ => by positivity))
  rw [sum_insert he,Finset.card_empty,pow_zero,sum_congr rfl
    (g := fun _ => t^g) (fun C h => by rw [(mem_filter.mp h).2]),sum_const,nsmul_eq_mul]

variable [Fintype V]

def treePressure (_G : Graph V E) (J : ℝ) :=
  (Fintype.card V:ℝ) * log 2 + Fintype.card E * log (cosh J)

omit [DecidableEq E] in
theorem factor (J : ℝ) :
    G.Z (fun _ => J) 0 = exp (treePressure G J) * gas G (tanh J) := by
  rw [Z_highTemp,treePressure,exp_add,exp_natCast_mul,exp_natCast_mul,
    exp_log (by norm_num),exp_log (cosh_pos J),gas,sum_filter]
  simp only [prod_const,card_univ,mul_assoc]
  congr 2
  apply sum_congr rfl
  intro A _
  split <;> simp_all

omit [DecidableEq E] in
theorem factor_cover (J : ℝ) {m : ℕ} (w : Wiring E m) :
    exp (G.gain (fun _ => J) 0 (treePressure G J) w) =
      gas (G.lift w) (tanh J) := by
  have eq : (G.coverZ (fun _ => J) 0 w) = (G.lift w).Z (fun _ => J) 0 := rfl
  rw [Graph.gain,exp_sub,exp_log (G.coverZ_pos ..),eq,factor]
  have iden : treePressure (G.lift w) J =
      m * treePressure G J := by
    simp only [treePressure,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    ring
  rw [iden,mul_div_cancel_left₀ _ (exp_pos _).ne']

end IsingGraphCovers.Circuit
