module
public import IsingGraphCovers.Paper01.PolymerTail
public import IsingGraphCovers.Paper01.SheetLDP

/-! Nonzero field at high temperature. From an exact positive finite expansion
and local weight bounds, derive the uniform pressure estimates and A(a,b). -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Polymer
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Circuit Hidden

open Bethe
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (g : ℕ) (h : ℝ)

/-- The remaining finite expansion input. The two identities are for the
true spin sum divided by the variational Bethe value. The constants bound
individual activities, with no dependence on m, a cut or a truncation radius. -/
def Expansion : Prop :=
  ∃ (D : ℕ) (s K L j : ℝ), 0 < s ∧ 0 ≤ K ∧ 0 < L ∧ 0 < j ∧
    ∀ J ∈ Ioc (0:ℝ) j,
      (∃ P : Gas E, exp (G.excess (fun _ => J) (fun _ => h) (Bethe.pressure G h (fun _ => J))) =
        P.sum ∧ shortest G g ⊆ P.atoms ∧
        ∀ C ∈ shortest G g, (s-K*J)*J^g ≤ P.w C) ∧
      ∀ (m : ℕ) (w : Wiring E m), ∃ P : Gas (E × Fin m),
        exp (G.gain (fun _ => J) (fun _ => h) (Bethe.pressure G h (fun _ => J)) w) =
          P.sum ∧ Nonempty (Local G w P g D (L*J) ((s+K*J)*J^g))

variable {G g h}

theorem Expansion.bounds (H : Expansion G g h) (bal : G.CycleBalance g) :
    Bethe.PolymerBounds G g h := by
  obtain ⟨D,s,K,L,j,hs,hK,hL,hj,gas⟩ := H
  let A := (2:ℝ)^D*L
  have hA : 0 < A := by unfold A; positivity
  let B := 2*A^(g+1)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨s,K+B,min j (1/2/A),hs,by positivity,by positivity,fun J hJ => ?_⟩
  have jp := hJ.1
  have low : A*J ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (le_min_iff.mp hJ.2).2
  obtain ⟨⟨P,eq,sub,lb⟩,lift⟩ := gas J ⟨jp,(le_min_iff.mp hJ.2).1⟩
  have hkb : K ≤ K+B := le_add_of_nonneg_right hB
  constructor
  · rw [eq,mul_assoc]
    refine P.lower sub (fun C hC => le_trans ?_ (lb C hC))
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hkb jp.le) s) (by positivity)
  have hp : 0 < A*J := by positivity
  have lt : A*J < 1 := by linarith
  refine ⟨2*Fintype.card E,by positivity,-log (A*J),neg_pos.mpr (log_neg hp lt),?_⟩
  intro m w hn R _ F hit
  obtain ⟨_,_,_,_,_,_,data⟩ := bal
  obtain ⟨Q,e,⟨q⟩⟩ := lift m w
  have bound := Polymer.gas_tail q (data m w hn).1 (by positivity) (by positivity)
    (by rw [← mul_assoc];exact low) hit
  rw [← e,exp_le_exp,← mul_assoc ((2:ℝ)^D)] at bound
  refine bound.trans (add_le_add ?_ ?_)
  · have err : 2*(A*J)^(g+1) = B*J*J^g := by unfold B;rw [mul_pow,pow_succ J];ring
    rw [err]
    conv_rhs => rw [add_mul]
    apply add_le_add
    · rw [← mul_assoc,mul_comm _ ((s+K*J):ℝ)]
      gcongr
    rw [← mul_assoc,mul_comm _ (B*J)]
    gcongr
    exact le_add_of_nonneg_left hK
  have eq' : exp (- -log (A*J) * R) = (A*J)^R := by
    rw [neg_neg,mul_comm,exp_natCast_mul,exp_log hp]
  rw [eq']
  have le : (A*J)^(R+1) ≤ (A*J)^R := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hp.le _) lt.le
  unfold A at le ⊢
  linarith [mul_le_mul_of_nonneg_left le (show 0 ≤ (Fintype.card E:ℝ)*m by positivity)]

theorem Expansion.laws (H : Expansion G g h) (bal : Circuit.TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      let p := Bethe.pressure G h (fun _ => J)
      G.UniformResidual (fun _ => J) (fun _ => h) p ∧
      G.WiringLaw (fun _ => J) (fun _ => h) p ∧
      G.TwoSpeeds (fun _ => J) (fun _ => h) p := by
  obtain ⟨j,hj,hb⟩ := (H.bounds bal.lift).warm bal.lift
  obtain ⟨_,_,_,_,y,_,_,_,hy,hy'⟩ := H
  refine ⟨min j y,lt_min hj hy,fun J hJ => ?_⟩
  have cut := hb J ⟨hJ.1,(le_min_iff.mp hJ.2).1⟩
  have nn (m : ℕ) (w : Wiring E m) : 0 ≤ G.gain (fun _ => J) (fun _ => h)
      (Bethe.pressure G h (fun _ => J)) w := by
    obtain ⟨P,eq,_⟩ := (hy' J ⟨hJ.1,(le_min_iff.mp hJ.2).2⟩).2 m w
    exact one_le_exp_iff.mp (eq.symm ▸ P.one)
  have law := cut.wiringLaw hc hr nn
  exact ⟨cut.two_sided hc hr nn,law,cut.residual.twoSpeeds hc hr cut.pos law.support⟩

end IsingGraphCovers.Polymer
