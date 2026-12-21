module
public import IsingGraphCovers.Paper01.BondComponents

/-! Push the finite bond law to the family of clusters meeting the pins.
The pinned partition identity and the probability of each cluster are derived. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cold.Bond
open Real Filter Set Ensemble
open scoped Topology Classical

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (J : E → ℝ) (h : ℝ)

open Piece
variable (D : Finset V)

def norm := exp (log (G.Z J (fun _ => h)) - ground G J h)
def atoms := (univ : Finset (Finset E)).biUnion fun A => touched G A D
def edgeCut (C : Finset V) := univ.filter fun e => ¬(G.src e ∈ C ↔ G.dst e ∈ C)

omit [DecidableEq E] in
theorem border {A : Finset E} {C : Finset V} (hc : C ∈ touched G A D) :
    Disjoint A (edgeCut G C) := by
  obtain ⟨c,_,rfl⟩ := mem_image.mp hc
  refine Finset.disjoint_left.mpr fun e he hh => (mem_filter.mp hh).2 ?_
  have eq : tag (opened G A) (G.dst e) = tag (opened G A) (G.src e) :=
    dst (opened G A) ⟨e,he⟩
  simp [cell,eq]

def law (hj : ∀ e, 0 ≤ J e) : Clusters V where
  pins := D
  atoms := atoms G D
  outcome := univ.image fun A => touched G A D
  p X := (∑ A : Finset E with touched G A D = X, mass G J h A) / norm G J h
  nn _ _ := div_nonneg (sum_nonneg fun _ _ => mass_nn G J h hj _) (exp_pos _).le
  total := by
    rw [← Finset.sum_div,Finset.sum_fiberwise_of_maps_to
      (g := fun A => touched G A D) (s := univ) (t := univ.image (fun A => touched G A D))
      (fun a ha => mem_image_of_mem _ ha),total]
    exact div_self (exp_pos _).ne'
  sub X hX := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hX
    exact fun _ hc => mem_biUnion.mpr ⟨A,hA,hc⟩
  separate X hX := by
    obtain ⟨A,_,rfl⟩ := mem_image.mp hX
    intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    refine Finset.disjoint_left.mpr fun x hx hx' => ne ?_
    exact congrArg _ ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
  hit C hC := by
    obtain ⟨A,_,hc⟩ := mem_biUnion.mp hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact ⟨v,mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,hv⟩

variable (hj : ∀ e, 0 ≤ J e)

omit [DecidableEq E] in
theorem integral (f : Finset (Finset V) → ℝ) :
    let B := law G J h D hj
    norm G J h * (∑ X ∈ B.outcome, B.p X * f X) =
    ∑ A : Finset E, mass G J h A * f (touched G A D) := by
  dsimp only [law]
  conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to (s := univ)
    (g := fun A => touched G A D) (t := univ.image (fun A => touched G A D))
    (fun _ ha => mem_image_of_mem _ ha)]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (show norm G J h ≠ 0 from (exp_pos _).ne'), Finset.sum_mul]
  exact sum_congr rfl fun A ha => by rw [(mem_filter.mp ha).2]

omit [DecidableEq E] in
theorem pinned_eq : pinned G J h D = norm G J h * (law G J h D hj).pin h := by
  unfold Clusters.pin
  rw [integral G J h D hj]
  unfold pinned
  have E := expansion G J h (fun s => ∀ v ∈ D, s v = decide (0 ≤ h))
  refine Eq.trans ?_ (Eq.trans E ?_)
  · congr!
  exact sum_congr rfl fun A _ => by rw [conditional,mass,mul_assoc]

theorem boundary_prob {L : ℝ} (hl : 0 ≤ L) (b : ∀ e, L+1 ≤ J e) (C : Finset V) :
    (law G J h D hj).prob C ≤ exp (-L * (edgeCut G C).card) := by
  have h0 := integral G J h D hj (fun X => if C ∈ X then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h0
  apply le_of_mul_le_mul_right _ (show 0 < norm G J h from exp_pos _)
  rw [mul_comm,Clusters.prob,h0,← sum_filter]
  apply le_trans _ (closed G J h hl b (edgeCut G C))
  exact sum_le_sum_of_subset_of_nonneg (fun A ha => mem_filter.mpr
    ⟨Finset.mem_univ _,border G D (mem_filter.mp ha).2⟩) (fun _ _ _ => mass_nn G J h hj _)

end IsingGraphCovers.Cold.Bond
