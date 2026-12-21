module
public import IsingGraphCovers.Paper01.Center
public import IsingGraphCovers.Paper01.Window
public import Mathlib.Tactic

/-! Part I, Theorems A(c,d) and C(a). A single reference tilt suffices.
The pressure interval can be strictly larger than the two limiting phases. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Real Filter Set
open scoped Topology
variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] (A : Ensemble M Ω)

def region (S : Set ℝ) : Finset Ω := by
  classical
  exact Finset.univ.filter fun i => A.pressure i ∈ S

@[simp] theorem mem_region {S : Set ℝ} {i : Ω} :
    i ∈ A.region S ↔ A.pressure i ∈ S := by classical simp [region]

@[simp] theorem compl_upper [DecidableEq Ω] (θ : ℝ) :
    (A.region (Ioi θ))ᶜ = A.region (Iic θ) := by ext i; simp

omit [NeZero M] in
theorem mass_univ [Nonempty Ω] (q : ℝ) : A.eventMass q Finset.univ = 1 := A.sum_prob q

omit [Fintype Ω] in
theorem logZ_eq (i : Ω) : log (A.Z i) = M * A.pressure i := by
  rw [pressure, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M : ℝ) ≠ 0)]

omit [NeZero M] in
theorem mass_nonempty {q v : ℝ} {S : Finset Ω} (h : exp v ≤ A.eventMass q S) :
    S.Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he, eventMass, Finset.sum_empty] at h
  exact (exp_pos v).not_ge h

variable [Nonempty Ω]

/-- Compare two masses, retaining the comparison mass after the change of tilt. -/
theorem ratio (S T : Finset Ω) (p q D : ℝ)
    (sep : ∀ i ∈ S, ∀ j ∈ T, (q-p) * (A.pressure i - A.pressure j) ≤ D) :
    A.eventMass q S * A.eventMass p T ≤
      exp (M * D) * A.eventMass p S * A.eventMass q T := by
  have pair (i : Ω) (hi : i ∈ S) (j : Ω) (hj : j ∈ T) :
      A.prob q i * A.prob p j ≤ exp (M * D) * A.prob p i * A.prob q j := by
    unfold prob weight
    rw [div_mul_div_comm, ← mul_div_assoc (exp _), div_mul_div_comm,
      mul_comm (A.total p), ← exp_add, ← exp_add, ← exp_add, A.logZ_eq i, A.logZ_eq j]
    apply div_le_div_of_nonneg_right _ (mul_pos (A.total_pos _) (A.total_pos _)).le
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (sep i hi j hj) (Nat.cast_nonneg (α := ℝ) M)]
  unfold eventMass
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (pair i hi)

theorem compare_exp {S T : Finset Ω} {p q D u v : ℝ}
    (hs : A.eventMass p S ≤ exp (M * u)) (ht : exp (M * v) ≤ A.eventMass p T)
    (sep : ∀ i ∈ S, ∀ j ∈ T, (q-p) * (A.pressure i - A.pressure j) ≤ D) :
    A.eventMass q S ≤ exp (M * (D+u-v)) * A.eventMass q T := by
  apply le_of_mul_le_mul_right _ (exp_pos ((M : ℝ)*v))
  calc
    _ ≤ A.eventMass q S * A.eventMass p T := mul_le_mul_of_nonneg_left ht (A.eventMass_nonneg ..)
    _ ≤ _ := A.ratio S T p q D sep
    _ ≤ exp (M * D) * exp (M * u) * A.eventMass q T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (exp_pos _).le)
        (A.eventMass_nonneg ..)
    _ = _ := by rw [mul_right_comm _ (A.eventMass q T), ← exp_add, ← exp_add]; ring_nf

theorem upper_exp {S T : Finset Ω} {p q D u v w : ℝ}
    (hs : A.eventMass p S ≤ exp (M * u)) (ht : exp (M * v) ≤ A.eventMass p T)
    (sep : ∀ i ∈ S, ∀ j ∈ T, (q-p) * (A.pressure i - A.pressure j) ≤ D)
    (hw : D+u-v ≤ w) : A.eventMass q S ≤ exp (M * w) :=
  (A.compare_exp hs ht sep).trans <|
    (mul_le_of_le_one_right (exp_pos _).le (A.eventMass_le_one ..)).trans <|
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw (by positivity))

def size (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)
theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_atTop : Tendsto size atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
theorem exp_decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => exp (size n * (-d))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (size_atTop.atTop_mul_const_of_neg (neg_neg_of_pos hd))

variable {X : ℕ → Type} [∀ n, Fintype (X n)]

/-- Exponential concentration at two pressures at a single reference sequence.
Neither the ratio of their masses nor the location of a median is assumed. -/
structure Peaks (B : ∀ n, Ensemble (n+1) (X n)) (c : ℕ → ℝ) (l h : ℝ) : Prop where
  lt : l < h
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ n i, |(B n).pressure i| ≤ C
  near : ∀ p, p = l ∨ p = h → ∀ d : ℝ, 0 < d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, exp (size n * (-ε)) ≤
      (B n).eventMass (c n) ((B n).region {x | |x-p| < d})
  far : ∀ d : ℝ, 0 < d → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
    (B n).eventMass (c n) ((B n).region {x | d ≤ |x-l| ∧ d ≤ |x-h|}) ≤
      exp (size n * (-δ))

end IsingGraphCovers.Ensemble
