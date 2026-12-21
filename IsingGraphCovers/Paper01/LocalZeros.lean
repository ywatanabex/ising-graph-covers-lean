module
public import IsingGraphCovers.Paper01.Replica
public import IsingGraphCovers.Paper01.SimpleZero

/-! Local zeros in Theorem A(e). The statements concern the original
finite replica functions in the coordinate z = M (q - q°). -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble
open Filter Set Metric
open scoped Topology
variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] [Nonempty Ω] (A : Ensemble M Ω)

theorem replica_simple_of_scaled (q : ℝ) (z : ℂ)
    (hs : deriv (A.scaledReplica q) z ≠ 0) :
    deriv A.replica (q + z/(M : ℂ)) ≠ 0 := by
  have hp : 0 < A.moment q := div_pos (A.total_pos q) (by positivity)
  have hd : Differentiable ℂ A.replica := by unfold replica; fun_prop
  let g := fun z : ℂ => q + z/(M : ℂ)
  have hg : HasDerivAt g (1/(M : ℂ)) z :=
    (((hasDerivAt_id' z).div_const (M : ℂ)).const_add (q : ℂ))
  have chain := ((hd (g z)).hasDerivAt.comp z hg)
  have eq : A.replica ∘ g = fun w => (A.moment q : ℂ) * A.scaledReplica q w :=
    funext (A.replica_factor q)
  rw [eq] at chain
  have iden := chain.unique (((A.scaled_deriv q z).differentiableAt.hasDerivAt).const_mul
    (A.moment q : ℂ))
  intro he
  change deriv A.replica (g z) = 0 at he
  rw [he,zero_mul] at iden
  exact (mul_ne_zero (by exact_mod_cast hp.ne') hs) iden.symm

namespace Peaks
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {c q : ℕ → ℝ} {l h θ : ℝ}

def lattice (l h : ℝ) (k : ℤ) : ℂ :=
  (2 * k + 1) * Real.pi * Complex.I / (h - l : ℝ)

/-- Each limiting disk eventually contains exactly one genuine finite zero.
Simplicity is for the derivative in q of the original partition function. -/
theorem local_zero (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q) (k : ℤ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in atTop,
      (∃! w, w ∈ closedBall (lattice l h k) r ∧
        (B n).replica (q n + w / (size n : ℂ)) = 0) ∧
      ∀ w ∈ closedBall (lattice l h k) r, deriv (B n).replica (q n + w / (size n : ℂ)) ≠ 0 := by
  let z := lattice l h k
  have hz : Complex.exp (z*l) + Complex.exp (z*h) = 0 :=
    (Rate.twoPoint_zero_iff H.lt z).mpr ⟨k,rfl⟩
  have hm : Tendsto (fun n => (B n).scaledReplica (q n) z) atTop (𝓝 0) := by
    have e := H.complex_limit ht hq (f := fun x => Complex.exp (z*x)) (by fun_prop)
    rw [hz,zero_div] at e
    exact e
  have hh := Rate.twoPoint_deriv_ne_zero H.lt hz
  obtain ⟨ρ,hρ,hr⟩ := stable_simple_zero
    (F := fun n => (B n).scaledReplica (q n)) (z := z)
    (fun n w => ((B n).scaled_deriv (q n) w).differentiableAt)
    hm (H.derivative_limit ht hq) (by fun_prop) (div_ne_zero hh (by norm_num))
  refine ⟨ρ,hρ,fun r hr' => ?_⟩
  filter_upwards [hr r hr'] with n hn
  have sc : (size n : ℂ) = ((n+1 : ℕ) : ℂ) := by simp [size]
  simp_rw [sc, replica_zeros]
  exact ⟨hn.1,fun w hw => (B n).replica_simple_of_scaled (q n) w (hn.2 w hw)⟩

/-- No additional zeros on compact sets disjoint from the lattice. -/
theorem no_extra_zeros (H : Peaks B c l h) (ht : θ ∈ Ioo l h) (hq : Half B θ q)
    {K : Set ℂ} (hk : IsCompact K) (avoid : ∀ k : ℤ, lattice l h k ∉ K) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (B n).replica (q n + z / (size n : ℂ)) ≠ 0 := by
  have free := eventually_zero_free (by fun_prop) (H.replica_limit ht hq) hk
    (fun z hz => div_ne_zero (fun he => by
      obtain ⟨k, rfl⟩ := (Rate.twoPoint_zero_iff H.lt z).mp he
      exact avoid k hz) (by norm_num))
  filter_upwards [free] with n hn z hz
  rw [show (size n : ℂ) = ((n+1 : ℕ) : ℂ) by simp [size], Ne, replica_zeros]
  exact hn z hz

end Peaks
end IsingGraphCovers.Ensemble
