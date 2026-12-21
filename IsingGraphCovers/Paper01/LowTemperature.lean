module
public import IsingGraphCovers.Paper01.ColdPieces
public import IsingGraphCovers.Paper01.Circuit

/-! Low-temperature reduction. Isolate the deterministic large-component
estimate and the zero-temperature limit of the supplied pressure. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set
open scoped Topology Classical

open Hidden Piece Circuit
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (h : ℝ) (P : (E → ℝ) → ℝ)

/-- All edge strengths can grow independently. -/
def Strong (Q : (E → ℝ) → Prop) :=
  ∃ L : ℝ, ∀ J, (∀ e, L ≤ J e) → Q J

/-- Normalized pressure of the base tends to zero from above. -/
def GroundLimit : Prop :=
  ∀ ε > (0:ℝ), Strong fun J => ground G J h ≤ P J ∧ P J < ground G J h + ε

def shortCycles {m : ℕ} (w : Wiring E m) (i : Idx (G.lift w)) (R : ℕ) :=
  (circuits (G.lift w)).filter fun A =>
    A.card ≤ R ∧ ∀ a ∈ A, mark (G.lift w) a = i

/-- The large-component input of §3, with the error measured per vertex.
Only a deterministic inequality on one connected component is needed. -/
def LargeComponentEstimate : Prop :=
  ∀ u > (0:ℝ), ∃ K : ℕ, Strong fun J =>
    ∃ (C c : ℝ) (R₀ : ℕ), 0 ≤ C ∧ 0 < c ∧
      ∀ (m : ℕ) (w : Wiring E m) (i : Idx (G.lift w)),
        K ≤ Fintype.card (Vert (G.lift w) i) → ∀ R ≥ R₀,
        ∀ S : Inputs E m, (∀ a ∈ S, mark (G.lift w) a = i) →
          Hits S (shortCycles G w i R) →
          net G J h (P J) w i ≤
            u*S.card + C*Fintype.card (Vert (G.lift w) i)*exp (-c*R)

variable {G h P}

theorem LargeComponentEstimate.reduce (H : LargeComponentEstimate G h P)
    {u : ℝ} (hu : 0 < u) : ∃ K, Strong fun J => Large G J h (P J) u K := by
  obtain ⟨K,L,H⟩ := H u hu
  refine ⟨K,L,fun J hJ => ?_⟩
  obtain ⟨C,c,R₀,hC,hc,bd⟩ := H J hJ
  refine ⟨C,c,R₀,hC,hc,fun m w i hi R hR => ?_⟩
  have det (A) (hA : A ∈ shortCycles G w i R) : Detours G w R A := by
    obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp hA
    exact detours (Finset.mem_filter.mp h1).2 h2
  obtain ⟨S,hit,s,loc⟩ := cut_short _ det
  have hs (a) (ha : a ∈ S) : mark (G.lift w) a = i := by
    obtain ⟨A,hA,h⟩ := loc a ha
    exact (Finset.mem_filter.mp hA).2.2 _ h
  exact ⟨S,⟨hs,s⟩,bd _ _ _ hi R hR S hs hit⟩

private theorem choose_cost {r a : ℝ} (hr : 2 ≤ r) (ha : 0 < a) :
    ∃ u > (0:ℝ), r*u < a ∧ a < u * (2*r-1) := by
  have h1 : 0 < r := by linarith
  have h2 : 0 < 2*r-1 := by linarith
  have h : a/(2*r-1) < a/r := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  obtain ⟨u,lo,hi⟩ := exists_between h
  exact ⟨u,lt_trans (by positivity) lo,
    by linarith [(lt_div_iff₀ h1).mp hi],(div_lt_iff₀ h2).mp lo⟩

private theorem tiny (K : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ 2^K * exp (-2*L) ≤ ε := by
  let L := max 0 (-log (ε/2^K) / 2)
  refine ⟨L,le_max_left _ _,?_⟩
  have h : -log (ε/2^K) / 2 ≤ L := le_max_right _ _
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact (le_log_iff_exp_le (by positivity)).mp (by linarith)

/-- All sufficiently strong positive couplings, allowing arbitrary ratios.
No separate count of small covering types or their automorphisms is needed. -/
theorem uniform_cold (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hp : GroundLimit G h P) (H : LargeComponentEstimate G h P) :
    Strong fun J => G.CutBound J (fun _ => h) (P J) := by
  obtain ⟨u,hu,gap,cost⟩ := choose_cost (r := G.cycleRank)
    (by exact_mod_cast hr) (pair_pos h (Fintype.card V))
  obtain ⟨K,L₀,h₀⟩ := H.reduce hu
  obtain ⟨L₁,h₁⟩ := hp _ (sub_pos.mpr gap)
  obtain ⟨L,hL,sm⟩ := tiny K (sub_pos.mpr cost)
  refine ⟨max L (max L₀ L₁),fun J hJ => ?_⟩
  have j (e) := le_trans (le_max_left ..) (hJ e)
  have j' (e) := le_trans (le_max_right ..) (hJ e)
  obtain ⟨lo,hi⟩ := h₁ J fun e => le_trans (le_max_right ..) (j' e)
  refine assemble G J h (P J) hc hr hu.le hL j lo
    (h₀ J fun e => le_trans (le_max_left ..) (j' e)) (by linarith) ?_
  unfold Graph.excess
  linarith [ground_lower G J h hc.nonempty]

theorem residual (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (hp : GroundLimit G h P) (H : LargeComponentEstimate G h P) :
    ∃ L : ℝ, ∀ J, (∀ e, L ≤ J e) → G.ResidualEstimate J (fun _ => h) (P J) := by
  obtain ⟨L,b⟩ := uniform_cold hc hr hp H
  exact ⟨L,fun J hJ => (b J hJ).residual⟩

end IsingGraphCovers.Cold
