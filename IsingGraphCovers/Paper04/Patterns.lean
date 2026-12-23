module
public import IsingGraphCovers.Paper04.Pieces

/-! Finite certificates on the base. A marked chord in a piece is
recoverable along a triangle which contains no other mark. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open CycleLift Restricted Finset Real

def diamonds : Finset Edges := (univ : Finset E).image (fun e => univ.erase e)
def pieces := faces ∪ diamonds

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def compatible (A B : Edges) (Z : Finset V) :=
  ∀ e ∈ A ∩ B, base.src e ∈ Z ↔ base.dst e ∈ Z

set_option maxHeartbeats 8000000 in
theorem merge_test : ∀ A ∈ faces, ∀ B ∈ faces, ∀ Z : Finset V,
    compatible A B Z → (∃ v ∈ vertices base A ∩ vertices base B, v ∈ Z) →
    vertices base A ∩ vertices base B ⊆ Z ∧ (A = B ∨ A ∪ B ∈ diamonds) := by
  unfold compatible
  decide

set_option maxHeartbeats 8000000 in
theorem seal_test : ∀ A ∈ diamonds, ∀ B ∈ faces, ∀ Z : Finset V,
    compatible A B Z → (∃ v ∈ vertices base A ∩ vertices base B, v ∈ Z) →
    vertices base B ⊆ Z ∧ (B ⊆ A ∨ A ∪ B = univ) := by
  unfold compatible
  decide

def marks (A : Edges) := if A ∈ faces then 1 else 2

set_option maxHeartbeats 8000000 in
theorem mark_test : ∀ A ∈ pieces, ∃ F : Edges, F ⊆ A ∧ F.card = marks A ∧
    ∀ a ∈ F, ∃ D ∈ faces, D ⊆ A ∧ a ∈ D ∧ ∀ b ∈ F, b ∈ D → b = a := by decide

def valid (A : Edges) := A.powerset.filter (IsEven base)

set_option maxHeartbeats 8000000 in
theorem inventory : ∀ A ∈ pieces, (valid A).card = 2 ^ marks A ∧
    ((valid A).filter (fun B => B.card = 0)).card = 1 ∧
    ((valid A).filter (fun B => B.card = 3)).card = marks A ∧
    ((valid A).filter (fun B => B.card ≠ 3 ∧ B.card ≠ 0)).card = marks A - 1 ∧
    ∀ B ∈ valid A, B.card ≠ 3 → B.card ≠ 0 → B.card = 4 := by decide

theorem polynomial {A : Edges} (ha : A ∈ pieces) (t : ℝ) :
    part base A t = 1 + marks A * t^3 + ((marks A:ℝ)-1)*t^4 := by
  obtain ⟨_,h0,h3,h4,h⟩ := inventory A ha
  have eq : evenSets base A = valid A := by ext; simp [Restricted.mem,valid]
  have z : 1 ≤ marks A := by unfold marks; split <;> decide
  rw [part,eq,← sum_filter_add_sum_filter_not (valid A) (fun B => B.card = 3),
    ← sum_filter_add_sum_filter_not ((valid A).filter (fun B => ¬ B.card = 3)) (fun B => B.card = 0),
    filter_filter,filter_filter]
  have eq0 : (valid A).filter (fun B => ¬ B.card = 3 ∧ B.card = 0) =
      (valid A).filter (fun B => B.card = 0) := filter_congr fun B _ => by omega
  rw [eq0]
  rw [sum_congr (s₁ := (valid A).filter (fun B => B.card = 3)) rfl
      (g := fun _ => t^3) (fun B hb => by rw [(mem_filter.mp hb).2]),
    sum_congr (s₁ := (valid A).filter (fun B => B.card = 0)) rfl
      (g := fun _ => t^0) (fun B hb => by rw [(mem_filter.mp hb).2]),
    sum_congr (s₁ := (valid A).filter (fun B => B.card ≠ 3 ∧ B.card ≠ 0)) rfl
      (g := fun _ => t^4) (fun B hb => by
        obtain ⟨hB,hn,hz⟩ := mem_filter.mp hb
        rw [h B hB hn hz])]
  simp only [sum_const,h0,h3,h4,nsmul_eq_mul,Nat.cast_sub z,Nat.cast_one]
  ring

theorem piece_cost {A : Edges} (ha : A ∈ pieces) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    part base A t ≤ exp (aDia t/2 * marks A) := by
  rw [polynomial ha,marks]
  split
  · have h := exp_le_exp.mpr (show aTri t ≤ aDia t / 2 by linarith [aDia_gt_two_aTri ht ht'])
    rw [aTri,exp_log (by positivity)] at h
    simpa using h
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),aDia,exp_log (by positivity)]
  ring_nf
  exact le_rfl

end IsingGraphCovers.Tetrahedron
