module
public import IsingGraphCovers.Paper04.Union
public import IsingGraphCovers.Paper04.All

/-! An orbit lower bound at arbitrary rank and a cyclic wiring of diamonds. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Filter Set Faces Residual
open scoped Topology Classical
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
  {G : Graph V E} {m : ℕ} {J : E → ℝ} {h : V → ℝ} {pB a t : ℝ}

theorem orbit_floor (T : RootedTree G) (hc : G.support.Connected) (hr : 1 ≤ G.cycleRank)
    (hm : 1 < m) (ht : 0 ≤ t) (u : Wiring (Chord T) m) (hs : Single u)
    (gain : m*a ≤ excessSum T J h pB m u) :
    t*a-(G.cycleRank-1:ℝ)-1/m ≤ connectedRate G J h pB t m := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hl := log_pos h1
  have hq := mul_nonneg ht hl.le
  let A := orbit u
  have sub : A ⊆ transitive (Chord T) m := by
    intro v hv
    obtain ⟨g,rfl⟩ := mem_orbit.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,renamed_single hs _⟩
  let q := t*log m
  let f := fun w => exp (q * excessSum T J h pB m w)
  have same (v) (hv : v ∈ A) : f v = f u := by
    obtain ⟨g,rfl⟩ := mem_orbit.mp hv
    unfold f excessSum
    rw [rename_lift,Graph.coverZ_relabel]
  have bound : (A.card:ℝ)*f u / ((m.factorial:ℝ)^G.cycleRank) ≤ indicatorMoment J h pB G m q := by
    rw [indicator_aligned T,mean,denom,chords T hc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_congr rfl same]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)
  have fac : (m.factorial:ℝ) ≤ (A.card:ℝ) * m := by
    exact_mod_cast (show m.factorial ≤ A.card * m from
      (orbit_card u).symm.le.trans (Nat.mul_le_mul_left _ (deck_bound hs)))
  have hpos : (0:ℝ) < m.factorial := by positivity
  have hA : (0:ℝ) < A.card := pos_of_mul_pos_left (hpos.trans_le fac) hp.le
  have fe := log_le_log hpos fac
  rw [log_mul hA.ne' hp.ne'] at fe
  have lb := log_le_log (show 0 < (A.card:ℝ)*f u / ((m.factorial:ℝ)^G.cycleRank) from
    div_pos (mul_pos hA (exp_pos _)) (by positivity)) bound
  rw [log_div (by unfold f; positivity) (by positivity),log_mul hA.ne' (exp_pos _).ne',
    log_pow] at lb
  unfold q at lb
  rw [log_exp] at lb
  rw [connectedRate,le_div_iff₀ (mul_pos hp hl),sub_mul,← mul_assoc (1/(m:ℝ)),one_div,
    inv_mul_cancel₀ hp.ne']
  have hr' : (1:ℝ) ≤ G.cycleRank := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_left gain hq,
    mul_le_mul_of_nonneg_left (factorial_gap m).2 (sub_nonneg.mpr hr')]

end IsingGraphCovers.Orbits
namespace IsingGraphCovers.Tetrahedron
open Real Restricted Finset Circuit Orbits Faces Residual Hidden
open scoped Classical
variable {m : ℕ} {J t : ℝ}

def diamond : Edges := univ.erase 5

theorem diamond_part (t : ℝ) : part base diamond t = 1+2*t^3+t^4 := by
  rw [polynomial (by decide : diamond ∈ pieces),show marks diamond = 2 by decide]
  push_cast
  ring

theorem copies {w : Wiring E m} (fixed : ∀ e ∈ diamond, w e = 1) (t : ℝ) (S : Finset (Fin m)) :
    part (base.lift w) (diamond ×ˢ S) t = (1+2*t^3+t^4)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [Restricted.empty]
  | @insert i S hi ih =>
    let f : V → Fin m := fun _ => i
    have fit : Fits w f diamond := by intro e he; rw [fixed e he]; rfl
    have d : Disjoint (vertices (base.lift w) (copySet f diamond))
        (vertices (base.lift w) (diamond ×ˢ S)) := by
      rw [fit.vertices]
      apply disjoint_left.mpr
      intro v hv hv'
      obtain ⟨x,_,rfl⟩ := mem_image.mp hv
      rcases mem_union.mp hv' with a|a
      · obtain ⟨⟨e,j⟩,h,eq⟩ := mem_image.mp a
        exact hi ((show j = i from congrArg Prod.snd eq) ▸ (mem_product.mp h).2)
      obtain ⟨⟨e,j⟩,h,eq⟩ := mem_image.mp a
      obtain ⟨he,hj⟩ := mem_product.mp h
      have e' : w e j = i := congrArg Prod.snd eq
      rw [fixed e he,Equiv.Perm.one_apply] at e'
      exact hi (e' ▸ hj)
    have eq : diamond ×ˢ insert i S = copySet f diamond ∪ diamond ×ˢ S := by
      ext ⟨e,j⟩
      simp [copySet,copyEdge,f]
      tauto
    rw [eq,Restricted.mul _ d,fit.part,diamond_part,ih,card_insert_of_notMem hi]
    exact (pow_succ' _ _).symm

theorem ring_floor (h : Small E 3 J) (hm : 1 < m) (ht : 0 ≤ t) :
    t*aDia (tanh J)-2-1/m ≤ connectedRate base (couplings J) 0 (P J) t m := by
  let b : Chord (tree 0) := ⟨5,by unfold RootedTree.IsTreeEdge; decide⟩
  let u : Wiring (Chord (tree 0)) m := fun d => if d = b then finRotate m else 1
  have tr : Single u := by
    refine ⟨hm.le,fun Q hp => (cyclic_single hm.le).2 Q ?_⟩
    intro _ i
    simpa [cyclic,u] using hp b i
  have hr : 1 ≤ base.cycleRank := by rw [rank]; decide
  have fixed : ∀ e ∈ diamond, liftTuple (tree 0) u e = 1 := by
    intro e he
    have ne : e ≠ b.val := (mem_erase.mp he).1
    by_cases h' : (tree 0).IsTreeEdge e
    · simp [liftTuple,RootedTree.alignedEquiv,h']
    have h'' : (⟨e,h'⟩ : Chord (tree 0)) ≠ b := fun f => ne (congrArg Subtype.val f)
    simp [liftTuple,RootedTree.alignedEquiv,h',u,h'']
  have e : (base.cycleRank:ℝ)-1 = 2 := by rw [rank]; norm_num
  rw [← e]
  apply orbit_floor (tree 0) conn hr hm ht u tr
  change _ ≤ base.gain (couplings J) 0 (P J) (liftTuple (tree 0) u)
  have := h.pos
  unfold couplings P
  rw [Bethe.tree_eq _ h.pos.le h.bethe,← exp_le_exp,factor_cover,
    exp_natCast_mul,aDia,exp_log (by positivity)]
  simpa only [card_univ,Fintype.card_fin] using
    (copies fixed (tanh J) univ).symm.le.trans (Restricted.lower _ _ h.pos.le)

end IsingGraphCovers.Tetrahedron
