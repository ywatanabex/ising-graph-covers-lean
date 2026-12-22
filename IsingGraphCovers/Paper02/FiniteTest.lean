module
public import IsingGraphCovers.Paper02.Surfaces
public import IsingGraphCovers.Paper01.DiagramWarm

/-! Part II, finite-type test. The equality of the first thresholds is
equivalent to one affine bound on all connected finite covers. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Orbits
open Real Set Filter
open scoped Classical Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {p : ℝ}

theorem LeadingLaw.equal_iff (L : LeadingLaw G J h p)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    tau G J h p = sigma G J h p ↔
      ∀ m (w : Wiring E m), (G.lift w).support.Connected →
        sigma G J h p * G.gain J h p w ≤ (G.cycleRank-1)*(m:ℝ)+1 := by
  obtain ⟨_,_,eq,H,_⟩ := L
  let ratio := fun z : ℕ × ℝ => ((G.cycleRank:ℝ)-1 + 1/z.1)/z.2
  have ne : (ratio '' profiles G J h p).Nonempty := by
    obtain ⟨w⟩ := Surfaces.connected_states hc hr 0
    exact ⟨_,_,⟨_,w.val,w.property,rfl⟩,rfl⟩
  have hp (m : ℕ) (w : Wiring E m) (hw : (G.lift w).support.Connected) :
      0 < (m:ℝ) ∧ 0 < G.gain J h p w := by
    obtain ⟨⟨_,i⟩⟩ := hw.nonempty
    exact ⟨Nat.cast_pos.mpr (Fin.pos i),sub_pos.mpr (H m w hw)⟩
  have bd : BddBelow (ratio '' profiles G J h p) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,⟨m,w,hw,rfl⟩,rfl⟩
    obtain ⟨hm,hg⟩ := hp m w hw
    have hr' : (1:ℝ) < G.cycleRank := by exact_mod_cast hr
    exact div_nonneg (add_nonneg (sub_nonneg.mpr hr'.le) (by positivity))
      (div_pos hg hm).le
  have test (m : ℕ) (w : Wiring E m) (hw : (G.lift w).support.Connected) :
      sigma G J h p ≤ ratio (m,G.gain J h p w/m) ↔
      sigma G J h p * G.gain J h p w ≤ (G.cycleRank-1)*(m:ℝ)+1 := by
    obtain ⟨hm,hg⟩ := hp m w hw
    dsimp only [ratio]
    rw [le_div_iff₀ (div_pos hg hm),← mul_div_assoc,div_le_iff₀ hm,add_mul,
      one_div_mul_cancel hm.ne']
  rw [eq,min_eq_left_iff,le_csInf_iff bd ne]
  constructor
  · intro h m w hw
    exact (test m w hw).mp (h _ ⟨_,⟨m,w,hw,rfl⟩,rfl⟩)
  rintro h _ ⟨_,⟨m,w,hw,rfl⟩,rfl⟩
  exact (test m w hw).mpr (h m w hw)

theorem LeadingLaw.witness (L : LeadingLaw G J h p)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    tau G J h p < sigma G J h p ↔
      ∃ (m : ℕ) (w : Wiring E m), (G.lift w).support.Connected ∧
        (G.cycleRank-1)*(m:ℝ)+1 < sigma G J h p * G.gain J h p w := by
  rw [lt_iff_le_and_ne,and_iff_right L.2.1,Ne,L.equal_iff hc hr]
  push Not
  rfl

theorem LeadingLaw.compare (L : LeadingLaw G J h p)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) {a e : ℝ}
    (line : sigma G J h p * a ≤ G.cycleRank-1) (err : sigma G J h p * e ≤ 1)
    (up : ∀ m (w : Wiring E m), (G.lift w).support.Connected → G.gain J h p w ≤ m*a+e) :
    tau G J h p = sigma G J h p := by
  apply (L.equal_iff hc hr).mpr
  intro m w hw
  refine (mul_le_mul_of_nonneg_left (up m w hw) (L.1.le.trans L.2.1)).trans ?_
  linarith [mul_le_mul_of_nonneg_right line (Nat.cast_nonneg (α := ℝ) m)]

end IsingGraphCovers.Orbits

namespace IsingGraphCovers.Orbits
open Set

/-- At zero field and sufficiently weak positive couplings the witness
criterion needs no hypothesis about either limiting moment. -/
theorem warm_witness {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J : E → ℝ, (∀ e, J e ∈ Ioc (0:ℝ) j) →
      let p := Bethe.pressure G 0 J
      tau G J 0 p < sigma G J 0 p ↔
        ∃ (m : ℕ) (w : Wiring E m), (G.lift w).support.Connected ∧
          (G.cycleRank-1)*(m:ℝ)+1 < sigma G J 0 p * G.gain J 0 p w := by
  obtain ⟨j,hj,L⟩ := high_temperature hc hr
  exact ⟨j,hj,fun J hJ => (L J hJ).witness hc hr⟩

end IsingGraphCovers.Orbits
