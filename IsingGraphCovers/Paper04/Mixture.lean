module
public import IsingGraphCovers.Paper04.Slow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Moving a cut inside the open gap costs exponentially little probability,
even for a different mixing distribution on real orders at each size. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Finset Filter Ensemble Chain MeasureTheory
open scoped Classical Topology
variable {J x y z : ℝ} {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (Ω n)]

def Mixture {α : Type} [Fintype α] (J : ℝ) (n : ℕ) (wire : α → States n) (ν : α → ℝ) :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ∀ S : Finset (States n),
    ∑ i ∈ univ.filter (fun i => wire i ∈ S), ν i = ∫ q, (covers J n).eventMass q S ∂ρ

theorem Mixture.dominated {α : Type} [Fintype α] {n : ℕ} {wire : α → States n} {ν : α → ℝ}
    (h : Mixture J n wire ν) : Dominated J n wire ν := by
  obtain ⟨ρ,hρ,eq⟩ := h
  intro S c bd
  rw [eq S]
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun q =>
    (covers J n).eventMass_nonneg q S) (integrable_const c) (Eventually.of_forall bd)) ?_
  simp

private theorem compare {α : Type} [DecidableEq α] {ν : α → ℝ} (nn : ∀ i, 0 ≤ ν i)
    {A B S : Finset α} (h : ∀ i ∈ A, i ∉ B → i ∈ S) :
    ∑ i ∈ A, ν i ≤ ∑ i ∈ B, ν i + ∑ i ∈ S, ν i := by
  rw [← sum_union_inter]
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => nn _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => nn _)
  intro i hi
  exact mem_union.mpr (or_iff_not_imp_left.mpr (h i hi))

theorem Law.move_cut (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    (hz : z ∈ Set.Ioo x 1) {ν : ∀ n, Ω n → ℝ} (wire : ∀ n, Ω n → States n)
    (nn : ∀ n i, 0 ≤ ν n i) (dom : ∀ n, Dominated J n (wire n) (ν n))
    (mass : Both ν (fun n i => X J n (wire n i)) y) :
    Both ν (fun n i => X J n (wire n i)) z := by
  obtain ⟨b,hb,bound⟩ := H.interior jump (lt_min hy.1 hz.1)
    ((min_le_left y z).trans (le_max_left ..)) (max_lt hy.2 hz.2)
  intro ε he
  let d := min ε b / 2
  have hd : 0 < d := by unfold d; positivity
  have hε : d+d ≤ ε := by unfold d; linarith [min_le_left ε b]
  have hd' : d+d ≤ b := by unfold d; linarith [min_le_right ε b]
  filter_upwards [bound,mass d hd,
    (exp_decay hd).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n h p small
  let f := fun i => X J n (wire n i)
  let S := univ.filter fun i => f i ∈ Set.Icc (min y z) (max y z)
  have hs : ∑ i ∈ S, ν n i ≤ exp (size n*(-b)) := by
    simpa only [mem_filter,mem_univ,true_and] using dom n _ _ h
  have gap : exp (size n*(-ε)) + exp (size n*(-b)) ≤ exp (size n*(-d)) := by
    have two (u : ℝ) (hu : d+d ≤ u) :
        exp (size n*(-u)) ≤ exp (size n*(-d))/2 := by
      calc
        _ ≤ exp (size n*(-d)+size n*(-d)) := exp_le_exp.mpr (by nlinarith [size_pos n])
        _ ≤ _ := by rw [exp_add]; nlinarith [exp_pos (size n*(-d))]
    linarith [two ε hε,two b hd']
  have c₁ : ∑ i ∈ above f y, ν n i ≤ ∑ i ∈ above f z, ν n i + ∑ i ∈ S, ν n i := by
    apply compare (nn n)
    simp only [above,S,mem_filter,mem_univ,true_and,not_lt,Set.mem_Icc]
    exact fun _ a b => ⟨(min_le_left ..).trans a.le,b.trans (le_max_right ..)⟩
  have c₂ : ∑ i ∈ (above f y)ᶜ, ν n i ≤ ∑ i ∈ (above f z)ᶜ, ν n i + ∑ i ∈ S, ν n i := by
    apply compare (nn n)
    simp only [above,S,mem_compl,mem_filter,mem_univ,true_and,not_lt,not_le,Set.mem_Icc]
    exact fun _ a b => ⟨(min_le_right ..).trans b.le,a.trans (le_max_left ..)⟩
  exact ⟨by linarith only [p.1,c₁,hs,gap],by linarith only [p.2,c₂,hs,gap]⟩

/-- One interior cut suffices for the maximum barrier exponent.
The chain may use auxiliary states and need not be reversible. -/
theorem Law.slow_mixture (H : Law J) (jump : Jump J x) (hy : y ∈ Set.Ioo x 1)
    {K : ∀ n, Ω n → Ω n → ℝ} {ν : ∀ n, Ω n → ℝ} (wire : ∀ n, Ω n → States n)
    (hK : ∀ n, Stochastic (K n)) (nn : ∀ n i, 0 ≤ ν n i) (one : ∀ n, ∑ i, ν n i = 1)
    (stat : ∀ n, Stationary (K n) (ν n)) (mix : ∀ n, Mixture J n (wire n) (ν n))
    (step : LocalMoves K (fun n i => X J n (wire n i)))
    (mass : Both ν (fun n i => X J n (wire n i)) y) :
    ∃ z ∈ Set.Ioo x 1, 0 < barrier x z ∧ IsMaxOn (barrier x) (Set.Icc x 1) z ∧
      Slow K ν (barrier x z) := by
  obtain ⟨z,hz,hp,max⟩ := jump.worst
  have dom := fun n => (mix n).dominated
  exact ⟨z,hz,hp,max,H.slow jump hz wire hK nn one stat dom step
    (H.move_cut jump hy hz wire nn dom mass)⟩

end IsingGraphCovers.Tetrahedron
