module
public import IsingGraphCovers.Paper01.Pinning
public import IsingGraphCovers.Paper01.SheetLDP

/-! Low temperature, arbitrary coupling ratios. Separate the finite cluster
and pinned-pressure inputs from the large-component estimate. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset Polymer

open Piece Hidden
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (h : ℝ) (P : (E → ℝ) → ℝ)

/-- Input to the pinning argument. The normalized pinned spin sum has an
upper bound measured against the ground-corrected Bethe density. The cluster
law specifies the ratio of the pinned to the unrestricted sum exactly. -/
def PinningInput : Prop :=
  ∃ (D : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (K : ℕ) (L : ℝ), 0 ≤ L → Strong fun J =>
    ∃ (C c : ℝ) (R₀ : ℕ), 0 ≤ C ∧ 0 < c ∧
      ∀ (m : ℕ) (w : Wiring E m) (i : Idx (G.lift w)),
        K ≤ Fintype.card (Vert (G.lift w) i) → ∀ R ≥ R₀,
        ∀ S : Inputs E m, (∀ a ∈ S, mark (G.lift w) a = i) →
          Hits S (shortCycles G w i R) →
          let H := part (G.lift w) i
          let N : ℝ := Fintype.card (Vert (G.lift w) i)
          let j := fun d : Edge (G.lift w) i => J d.val.1
          ∃ A : Clusters (Vert (G.lift w) i), A.pins.card ≤ 2*S.card ∧
            Nonempty (A.Data D K R γ c L) ∧
            pinned H j h A.pins = exp (log (H.Z j (fun _ => h)) - ground H j h) * A.pin h ∧
            pinned H j h A.pins ≤ exp (N*density G J h (P J) + C*N*exp (-c*R))

variable {G h P}

theorem PinningInput.large (H : PinningInput G h P) : LargeComponentEstimate G h P := by
  obtain ⟨D,γ,hg,setup⟩ := H
  intro u hu
  obtain ⟨K,L,hL,hk⟩ := pin_constants D hg (half_pos hu)
  obtain ⟨L',s⟩ := setup K L hL
  refine ⟨K,L',fun J hJ => ?_⟩
  obtain ⟨C,c,R₀,hC,hc,b⟩ := s J hJ
  refine ⟨C+1,c,R₀,by positivity,hc,fun m w i hi R hR S loc hit => ?_⟩
  obtain ⟨A,pins,⟨law⟩,eq,bound⟩ := b m w i hi R hR S loc hit
  rw [eq] at bound
  have step := (mul_le_mul_of_nonneg_left (hk _ A R c h law) (exp_pos _).le).trans bound
  rw [← exp_add,exp_le_exp] at step
  have pn : (A.pins.card:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast pins
  unfold net
  linarith [mul_le_mul_of_nonneg_left pn hu.le]

theorem PinningInput.residual (H : PinningInput G h (Bethe.pressure G h))
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ L : ℝ, ∀ J, (∀ e, L ≤ J e) →
      G.ResidualEstimate J (fun _ => h) (Bethe.pressure G h J) :=
  Bethe.low_temperature G hc hr h H.large

theorem PinningInput.laws (H : PinningInput G h (Bethe.pressure G h))
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (nn : Strong fun J => ∀ m (w : Wiring E m),
      0 ≤ G.gain J (fun _ => h) (Bethe.pressure G h J) w) :
    Strong fun J =>
      let p := Bethe.pressure G h J
      G.UniformResidual J (fun _ => h) p ∧ G.WiringLaw J (fun _ => h) p ∧
      G.TwoSpeeds J (fun _ => h) p := by
  obtain ⟨L,c⟩ := uniform_cold hc hr (Bethe.ground_limit G hc hr h) H.large
  obtain ⟨L',a⟩ := nn
  refine ⟨max L L',fun J hJ => ?_⟩
  have cut := c J (fun e => le_trans (le_max_left ..) (hJ e))
  have pos := a J (fun e => le_trans (le_max_right ..) (hJ e))
  have W := cut.wiringLaw hc hr pos
  exact ⟨cut.two_sided hc hr pos,W,cut.residual.twoSpeeds hc hr W.pos W.support⟩

end IsingGraphCovers.Cold
