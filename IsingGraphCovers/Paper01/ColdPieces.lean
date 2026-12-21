module
public import IsingGraphCovers.Paper01.ColdSpins
public import IsingGraphCovers.Paper01.PieceCost

/-! From component estimates to the deterministic cut bound, with individual couplings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold
open Real Filter Set
open scoped Topology Classical

open Finset Piece Hidden
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (J : E → ℝ) (h pB : ℝ) {m : ℕ} (w : Wiring E m)

def density := (pB - ground G J h) / Fintype.card V

def net (c : Idx (G.lift w)) :=
  log ((part (G.lift w) c).Z (fun d => J d.val.1) (fun _ => h)) -
    ground (part (G.lift w) c) (fun d => J d.val.1) h -
    Fintype.card (Vert (G.lift w) c) * density G J h pB

omit [Fintype E] [DecidableEq V] in
theorem sum_vertices :
    ∑ c : Idx (G.lift w), (Fintype.card (Vert (G.lift w) c):ℝ) =
      Fintype.card V * (m:ℝ) := by
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv (tag (G.lift w)))
  rw [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] at he
  unfold Vert
  exact_mod_cast he

theorem sum_net (hv : Nonempty V) :
    ∑ c, net G J h pB w c = G.gain J (fun _ => h) pB w := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos_iff.mpr hv)
  have e : G.coverZ J (fun _ => h) w =
      (G.lift w).Z (fun a => J a.1) (fun _ => h) := rfl
  rw [Graph.gain,e,Piece.factor_log]
  unfold net ground
  simp only [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,sum_vertices]
  rw [Fintype.sum_fiberwise (mark (G.lift w)) (fun a => J a.1),Fintype.sum_prod_type_right]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold density ground
  field_simp
  ring

/-- Quantitative form of the large-component input. Each set S stays inside
one connected component, and has short detours after simultaneous deletion. -/
def Large (u : ℝ) (K : ℕ) : Prop :=
  ∃ (C c : ℝ) (R₀ : ℕ), 0 ≤ C ∧ 0 < c ∧
    ∀ (m : ℕ) (w : Wiring E m) (i : Idx (G.lift w)),
      K ≤ Fintype.card (Vert (G.lift w) i) → ∀ R ≥ R₀,
      ∃ S, Local G w i R S ∧ net G J h pB w i ≤
        u*S.card + C*Fintype.card (Vert (G.lift w) i)*exp (-c*R)

theorem assemble (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    {u L : ℝ} {K : ℕ} (hu : 0 ≤ u) (hL : 0 ≤ L) (hJ : ∀ e, L ≤ J e)
    (hp : ground G J h ≤ pB) (hbig : Large G J h pB u K)
    (hsmall : pair h (Fintype.card V) + 2^K * exp (-2*L) ≤ u * (2*G.cycleRank-1:ℝ))
    (hgap : G.cycleRank * u < G.excess J (fun _ => h) pB) :
    G.CutBound J (fun _ => h) pB := by
  obtain ⟨C,c,R₀,hC,hc',large⟩ := hbig
  refine ⟨u,C*Fintype.card V,c,max R₀ (2*K),hu,hgap,by positivity,hc',?_⟩
  intro m w hn R hR
  have each (i : Idx (G.lift w)) : ∃ S, Local G w i R S ∧
      net G J h pB w i ≤ u*S.card + C*Fintype.card (Vert (G.lift w) i)*exp (-c*R) := by
    by_cases hi : K ≤ Fintype.card (Vert (G.lift w) i)
    · exact large m w i hi R (by omega)
    obtain ⟨S,localS,bd⟩ := small_set (G := G) (w := w) hc hr hn i
      (show 2 * Fintype.card (Vert (G.lift w) i) ≤ R by omega)
    have hsize := (Piece.rank G w i hc hr hn).1
    have hcost : 2*(G.cycleRank:ℝ)-1 ≤ S.card := by
      have : 2*G.cycleRank ≤ S.card + 1 := by omega
      rw [sub_le_iff_le_add];exact_mod_cast this
    have small := ground_upper (part (G.lift w) i) (fun d => J d.val.1) h
      (part_conn ..) hL (fun d => hJ d.val.1) (le_of_not_ge hi)
      (show Fintype.card V ≤ Fintype.card (Vert (G.lift w) i) by omega)
    have hn' : 0 ≤ density G J h pB := div_nonneg (sub_nonneg.mpr hp) (by positivity)
    refine ⟨S,localS,?_⟩
    unfold net
    apply le_add_of_le_of_nonneg _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hcost hu, mul_nonneg
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Vert (G.lift w) i))) hn']
  choose S hS hgain using each
  rw [← sum_net _ _ _ _ _ hc.nonempty]
  apply (sum_le_sum (fun i _ => hgain i)).trans
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,sum_vertices]
  have cost : ∑ i, ((S i).card:ℝ) ≤ capacity G w R := by exact_mod_cast combine S hS
  linarith [mul_le_mul_of_nonneg_left cost hu]

end IsingGraphCovers.Cold
