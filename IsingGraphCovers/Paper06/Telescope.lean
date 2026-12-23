module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic

/-! Paper VI, Lemma 5.11, equation (5.10):
the exact algebraic steps of the proof of the cut-path lemma.

**Step 1 (exact telescoping).** For maps `φ k : X → X` on an additive group
put `Ψ 0 = id`, `Ψ (i+1) = Ψ i ∘ φ i` (so `Ψ i = φ 0 ∘ ⋯ ∘ φ (i-1)`), and for
any inputs `z` let `r i = φ i (z (i+1)) - z i` be the BP defect on `a_i`.
`telescope` proves, with no hypothesis on the maps,
`Ψ p (z p) - Ψ 1 (z 1) = ∑_{i=1}^{p-1} (Ψ i (z i + r i) - Ψ i (z i))`,
the displayed identity of Step 1 ("no induction and no accumulation of
errors"). `hasDerivAt_Psi` is the scalar chain rule used for
`Ψ_i' = diag_r(U_i^r)` on `Σ`: if `φ k (z (k+1)) = z k` and `φ k` has
derivative `μ k` at `z (k+1)`, then `Ψ i` has derivative `∏_{k<i} μ k` at `z i`.

**Step 2 (joining).** A row is a `2 × 2` array (first index: first
configuration) whose `(0,0)` entry is principal; the complementary
components are `r = 1 ↔ (1,0)`, `r = 2 ↔ (0,1)`, `r = 3 ↔ (1,1)`.
`contract c₁ c₂ X A Y B` contracts the first indices of the four rows by the
connection `c₁` and the second indices by `c₂` (`true` = new); under the old
connection `X` is joined with `Y` and `A` with `B`, under the new one `X` with
`B` and `A` with `Y`. The insertion is
`½{(n,n) + (n,o) - (o,n) - (o,o)}`. With the generic rows `A = B` principal
(complementary entries vanishing on `Σ`):
* `insertion_old`: if `X` (at `v_i`) and `Y` (at `u_j`) are joined by the old
  edge (`s_η = -1`), the insertion is exactly `-(X₁Y₁ + ½ X₃Y₃)`;
* `insertion_new`: if they are joined by the new edge (`s_η = +1`), it is
  exactly `X₁Y₁ + ½ X₃Y₃`.
In particular the coefficients are `(α₁, α₂, α₃) = (1, 0, ½)`: no term in
`X₂Y₂`, none quadratic in `X` or `Y` alone, no cross term between different
components, and the principal entries drop out. The doubled identities
`insertion2_old`, `insertion2_new` hold over any commutative ring.

**Step 2, matrix form.** `joined_eq_bilinear`: if `ω^L_r = ∑_i U r i g(d i, r)`
and `ω^R_r = ∑_j V r j g(f j, r)`, then `s ∑_r α_r ω^L_r ω^R_r = gᵀ C g` with
`C_{(h,r),(h',r')} = s [r = r'] α_r ∑_{d i = h, f j = h'} U r i V r j`
(several positions may give the same base half-edge).

Not formalized: the analytic part (mean-value representation of the
telescoping terms, holomorphic error bounds, integration by parts, and the
summation over words). -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Telescope
open Finset

section Step1
variable {X : Type*} (φ : ℕ → X → X)

/-- `Ψ i = φ 0 ∘ φ 1 ∘ ⋯ ∘ φ (i-1)`. -/
def Psi : ℕ → X → X
  | 0 => id
  | i + 1 => Psi i ∘ φ i

@[simp] theorem Psi_zero : Psi φ 0 = id := rfl
theorem Psi_succ (i : ℕ) : Psi φ (i + 1) = Psi φ i ∘ φ i := rfl
@[simp] theorem Psi_one : Psi φ 1 = φ 0 := rfl

variable [AddCommGroup X]

/-- The defect of belief propagation on `a_i`: `r i = φ i (z (i+1)) - z i`. -/
def defect (z : ℕ → X) (i : ℕ) : X := φ i (z (i + 1)) - z i

theorem Psi_add_defect (z : ℕ → X) (i : ℕ) :
    Psi φ i (z i + defect φ z i) = Psi φ (i + 1) (z (i + 1)) := by
  simp [defect, Psi_succ]

/-- Lemma 5.11, Step 1: the changed row is exactly a telescoping sum,
`Ψ_p(z_p) - Ψ_1(z_1) = ∑_{i=1}^{p-1} {Ψ_i(z_i + r_i) - Ψ_i(z_i)}`. -/
theorem telescope (z : ℕ → X) {p : ℕ} (hp : 1 ≤ p) :
    Psi φ p (z p) - Psi φ 1 (z 1) =
      ∑ i ∈ Ico 1 p, (Psi φ i (z i + defect φ z i) - Psi φ i (z i)) := by
  induction p, hp using Nat.le_induction with
  | base => simp
  | succ p hp ih =>
    rw [sum_Ico_succ_top hp, ← ih, Psi_add_defect]
    abel

end Step1

section Chain
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- On `Σ` (all defects vanish: `φ k (z (k+1)) = z k`), the derivative of
`Ψ i` at `z i` is the product of the local derivatives `μ k`, `k < i`. -/
theorem hasDerivAt_Psi (φ : ℕ → 𝕜 → 𝕜) (z μ : ℕ → 𝕜)
    (hfix : ∀ k, φ k (z (k + 1)) = z k) (hd : ∀ k, HasDerivAt (φ k) (μ k) (z (k + 1))) :
    ∀ i, HasDerivAt (Psi φ i) (∏ k ∈ range i, μ k) (z i) := by
  intro i
  induction i with
  | zero => simpa using hasDerivAt_id (z 0)
  | succ i ih =>
    rw [Psi_succ, prod_range_succ]
    have h := ih
    rw [← hfix i] at h
    exact h.comp (z (i + 1)) (hd i)

end Chain

section Step2
variable {R : Type*} [CommRing R]

/-- A row: a `2 × 2` array; first index for the first configuration. -/
abbrev Row (R : Type*) := Fin 2 → Fin 2 → R

/-- The row with principal entry `1` and vanishing complementary entries. -/
def principal : Row R := fun s t => if s = 0 ∧ t = 0 then 1 else 0

/-- Contract the first indices of the four rows according to `c₁` and the
second according to `c₂` (`true` = new). Old: `X–Y`, `A–B`; new: `X–B`, `A–Y`. -/
def contract (c₁ c₂ : Bool) (X A Y B : Row R) : R :=
  ∑ s : Fin 2, ∑ s' : Fin 2, ∑ t : Fin 2, ∑ t' : Fin 2,
    X s t * A s' t' * Y (if c₁ then s' else s) (if c₂ then t' else t) *
      B (if c₁ then s else s') (if c₂ then t else t')

/-- Twice the insertion: `(n,n) + (n,o) - (o,n) - (o,o)`. -/
def insertion2 (X A Y B : Row R) : R :=
  contract true true X A Y B + contract true false X A Y B -
    contract false true X A Y B - contract false false X A Y B

/-- Old closing edge (`s_η = -1`): twice the insertion is `-(2X₁Y₁ + X₃Y₃)`. -/
theorem insertion2_old (X Y : Row R) :
    insertion2 X principal Y principal = -(2 * (X 1 0 * Y 1 0) + X 1 1 * Y 1 1) := by
  simp [insertion2, contract, principal, Fin.sum_univ_two]
  ring

/-- New closing edge (`s_η = +1`): twice the insertion is `2X₁Y₁ + X₃Y₃`. -/
theorem insertion2_new (X Y : Row R) :
    insertion2 X principal principal Y = 2 * (X 1 0 * Y 1 0) + X 1 1 * Y 1 1 := by
  simp [insertion2, contract, principal, Fin.sum_univ_two]
  ring

variable {K : Type*} [Field K]

/-- The insertion `½{(n,n) + (n,o) - (o,n) - (o,o)}`. -/
def insertion (X A Y B : Row K) : K := insertion2 X A Y B / 2

/-- The coefficients `(α₁, α₂, α₃) = (1, 0, ½)` on the components
`(1,0), (0,1), (1,1)`; the principal component has coefficient `0`. -/
def alpha (c : Fin 2 × Fin 2) : K :=
  if c = (1, 0) then 1 else if c = (1, 1) then 1 / 2 else 0

theorem alpha_values :
    alpha (K := K) (1, 0) = 1 ∧ alpha (K := K) (0, 1) = 0 ∧
      alpha (K := K) (1, 1) = 1 / 2 ∧ alpha (K := K) (0, 0) = 0 := by
  simp [alpha]

/-- The joining identity with the coefficients `α`, for an old closing edge. -/
theorem insertion_old [NeZero (2 : K)] (X Y : Row K) :
    insertion X principal Y principal = -∑ c : Fin 2 × Fin 2, alpha c * (X c.1 c.2 * Y c.1 c.2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [insertion, insertion2_old, Fintype.sum_prod_type]
  simp [alpha, Fin.sum_univ_two]
  field_simp

/-- The joining identity with the coefficients `α`, for a new closing edge. -/
theorem insertion_new [NeZero (2 : K)] (X Y : Row K) :
    insertion X principal principal Y = ∑ c : Fin 2 × Fin 2, alpha c * (X c.1 c.2 * Y c.1 c.2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  rw [insertion, insertion2_new, Fintype.sum_prod_type]
  simp [alpha, Fin.sum_univ_two]
  field_simp

private theorem fiber_sum {H ι : Type*} [Fintype H] [DecidableEq H] (I : Finset ι)
    (d : ι → H) (u : ι → K) (g : H → K) :
    ∑ i ∈ I, u i * g (d i) = ∑ h, g h * ∑ i ∈ I.filter (fun i => d i = h), u i := by
  rw [← sum_fiberwise I d]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2]
  ring

/-- Step 2, matrix form. Left positions `I` with base half-edges `d i` and
weights `U c i`, right positions `J` with `f j` and `V c j`. The joined
expression `s ∑_c α_c ω^L_c ω^R_c` equals `gᵀ C g`, with `C` supported on equal
components and `C_{(h,c),(h',c)} = s α_c ∑_{d i = h} ∑_{f j = h'} U c i V c j`. -/
theorem joined_eq_bilinear {H ι κ : Type*} [Fintype H] [DecidableEq H]
    (I : Finset ι) (J : Finset κ) (d : ι → H) (f : κ → H)
    (U : Fin 2 × Fin 2 → ι → K) (V : Fin 2 × Fin 2 → κ → K)
    (g : H × (Fin 2 × Fin 2) → K) (s : K) :
    s * ∑ c, alpha c * ((∑ i ∈ I, U c i * g (d i, c)) * (∑ j ∈ J, V c j * g (f j, c))) =
      ∑ h : H, ∑ h' : H, ∑ c, g (h, c) *
        (s * alpha c * ∑ i ∈ I.filter (fun i => d i = h),
          ∑ j ∈ J.filter (fun j => f j = h'), U c i * V c j) * g (h', c) := by
  have hc : ∀ c, s * (alpha c * ((∑ i ∈ I, U c i * g (d i, c)) *
      (∑ j ∈ J, V c j * g (f j, c)))) =
      ∑ h : H, ∑ h' : H, g (h, c) * (s * alpha c * ∑ i ∈ I.filter (fun i => d i = h),
        ∑ j ∈ J.filter (fun j => f j = h'), U c i * V c j) * g (h', c) := by
    intro c
    rw [fiber_sum I d (U c) (fun h => g (h, c)), fiber_sum J f (V c) (fun h => g (h, c)),
      sum_mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun h' _ => ?_
    rw [← sum_mul_sum]
    ring
  calc _ = ∑ c, ∑ h : H, ∑ h' : H, g (h, c) * (s * alpha c * ∑ i ∈ I.filter (fun i => d i = h),
        ∑ j ∈ J.filter (fun j => f j = h'), U c i * V c j) * g (h', c) := by
          rw [mul_sum]; exact sum_congr rfl fun c _ => hc c
    _ = ∑ h : H, ∑ c, ∑ h' : H, g (h, c) * (s * alpha c * ∑ i ∈ I.filter (fun i => d i = h),
        ∑ j ∈ J.filter (fun j => f j = h'), U c i * V c j) * g (h', c) := sum_comm
    _ = _ := sum_congr rfl fun h _ => sum_comm

end Step2

end IsingGraphCovers.Telescope
