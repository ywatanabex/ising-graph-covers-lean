module
public import IsingGraphCovers.Paper01.HiddenMoment

/-! A deterministic pressure inequality suffices for (R). All averages below are
on the actual finite labelled space. Neither the pressure range nor (R) is an input. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Graph
open Real Filter Set
open scoped Topology Classical

open Hidden
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (pB : ℝ)

def gain {m : ℕ} (w : Wiring E m) := log (G.coverZ J h w) - m * pB

/-- A uniform, deterministic bound on the gain of every section-free cover,
with strict slack in the coefficient of the recoverable edges. -/
def CutBound : Prop :=
  ∃ (b C c : ℝ) (R₀ : ℕ), 0 ≤ b ∧ G.cycleRank * b < G.excess J h pB ∧
    0 ≤ C ∧ 0 < c ∧
    ∀ (m : ℕ) (w : Wiring E m), ¬ G.HasSheet w → ∀ R ≥ R₀,
      G.gain J h pB w ≤ b * capacity G w R + C * m * exp (-c * R)

variable {G J h pB}

omit [DecidableEq E] in
theorem CutBound.pos (H : G.CutBound J h pB) : 0 < G.excess J h pB := by
  obtain ⟨b,_,_,_,hb,h,_⟩ := H
  exact lt_of_le_of_lt (by positivity) h

private theorem slope {r a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (h : r*b < a) :
    ∃ ε > (0:ℝ), ∃ δ > (0:ℝ), (r/a+ε)*b ≤ 1-3*δ := by
  have ht : r/a*b < 1 := by
    rw [div_mul_eq_mul_div,div_lt_one ha]; exact h
  let d := 1-r/a*b
  have hd : 0 < d := by unfold d; linarith
  refine ⟨d/(2*(b+1)), by positivity,d/6,by positivity,?_⟩
  have h' : d/(2*(b+1))*b ≤ d/2 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold d at *
  linarith

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
private theorem radius {δ : ℝ} (hd : 0 < δ) (E : Type) [Fintype E] :
    ∃ α > (0:ℝ), α * log (alphabet E) ≤ δ := by
  have h := log_nonneg (alphabet_ge E)
  refine ⟨δ/(1+log (alphabet E)),by positivity,?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- This estimate simultaneously controls every nonnegative subcritical tilt. -/
theorem CutBound.uniform (H : G.CutBound J h pB) :
    ∃ (ε δ C : ℝ), 0 < ε ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ᶠ m : ℕ in atTop, ∀ q ∈ Icc (0:ℝ) ((G.cycleRank / G.excess J h pB + ε)*log m),
      G.residualMoment J h pB m q ≤ exp (C * (m:ℝ)^(1-δ)) := by
  have ha := H.pos
  obtain ⟨b,C,c,R₀,hb,hgap,hC,hc,hgain⟩ := H
  obtain ⟨ε,he,δ,hd,sl⟩ := slope ha hb hgap
  obtain ⟨α,hα,hb'⟩ := radius hd E
  let L := G.cycleRank / G.excess J h pB + ε
  have hl : 0 < L := by unfold L; positivity
  let d := min δ (α*c/2)
  refine ⟨ε,d,L*C*exp c + 2*Fintype.card E,he,lt_min hd (by positivity),by positivity,?_⟩
  filter_upwards [cutoff hα hc (alphabet E) (alphabet_ge E) R₀, eventually_ge_atTop 1]
    with m hR hm q hq
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h0 := log_nonneg h1
  obtain ⟨R,hr,hcode,htail⟩ := hR
  let B := L*C*exp c * (m:ℝ)^(1-d)
  let f := fun w : Wiring E m => if ¬ G.HasSheet w then exp (q*G.gain J h pB w) else 0
  have hq' : q ≤ L * log m := hq.2
  have bound (w : Wiring E m) (hw : 0 < f w / exp B) :
      f w / exp B ≤ exp ((1-3*δ)*log m * capacity G w R) := by
    have hw' : ¬ G.HasSheet w := by
      intro hw'
      simp [f,hw'] at hw
    unfold f
    rw [ite_eq_left hw',← exp_sub,exp_le_exp]
    have b1 : q*b ≤ (1-3*δ)*log m := by
      have a' : L*b ≤ 1-3*δ := sl
      linarith [mul_le_mul_of_nonneg_right hq' hb,mul_le_mul_of_nonneg_right a' h0]
    have b2 : q * (C*m*exp (-c*R)) ≤ B := by
      calc
        _ ≤ (L*log m)*(C*m*exp (-c*R)) := by gcongr
        _ = L*C*(log m*m*exp (-c*R)) := by ring
        _ ≤ L*C*(exp c * (m:ℝ)^(1-d)) := by
          refine mul_le_mul_of_nonneg_left (htail.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h1
            (by unfold d; linarith [min_le_right δ (α*c/2)])) (exp_pos c).le
        _ = _ := by unfold B;ring
    linarith [mul_le_mul_of_nonneg_left (hgain m w hw' R hr) hq.1,
      mul_le_mul_of_nonneg_right b1 (Nat.cast_nonneg (α := ℝ) (capacity G w R))]
  have hM := moment_le G h1 (hcode.trans (mul_le_mul_of_nonneg_left hb' h0))
    (fun w => f w / exp B) bound
  change Residual.mean Finset.univ f ≤ _
  unfold Residual.mean at *
  rw [← Finset.sum_div,div_right_comm,div_le_iff₀ (exp_pos B),mul_comm,← exp_add] at hM
  refine hM.trans (exp_le_exp.mpr ?_)
  unfold B
  have he' : (m:ℝ)^(1-δ) ≤ (m:ℝ)^(1-d) :=
    rpow_le_rpow_of_exponent_le h1 (by unfold d; linarith [min_le_left δ (α*c/2)])
  linarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) (Fintype.card E))]

theorem CutBound.residual (H : G.CutBound J h pB) : G.ResidualEstimate J h pB := by
  obtain ⟨ε,δ,C,he,hd,hC,hu⟩ := H.uniform
  refine ⟨ε,δ,C,he,hd,?_⟩
  have ha := H.pos
  filter_upwards [hu,eventually_ge_atTop 1] with m hb hm
  have hl := log_nonneg (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  have b := hb ((G.cycleRank / G.excess J h pB + ε)*log m) ⟨by positivity,le_rfl⟩
  by_cases hc : 0 < G.residualMoment J h pB m ((G.cycleRank / G.excess J h pB + ε)*log m)
  · exact (log_le_iff_le_exp hc).mpr b
  have hn : 0 ≤ G.residualMoment J h pB m ((G.cycleRank / G.excess J h pB + ε)*log m) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> positivity)
      (Residual.denom_pos ..).le
  rw [le_antisymm (le_of_not_gt hc) hn,log_zero]
  positivity

end IsingGraphCovers.Graph
