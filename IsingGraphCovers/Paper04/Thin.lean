module
public import IsingGraphCovers.Paper04.Ratio
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The near-endpoint layers with a nonempty remainder have vanishing mass. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Finset Filter Ensemble
open scoped Classical Topology
variable {J B : ℝ}

def thin (δ : ℝ) (n : ℕ) := univ.filter fun w =>
  0 < missing n w ∧ (missing n w:ℝ) ≤ δ*size n

private def layers (δ : ℝ) (n : ℕ) :=
  (range (n+2)).filter fun h : ℕ => 0 < h ∧ (h:ℝ) ≤ δ*size n

private theorem split_layers (J δ q : ℝ) (n : ℕ) :
    (covers J n).eventMass q (thin δ n) =
    ∑ h ∈ layers δ n, (covers J n).eventMass q (layer n h) := by
  have sub (w) (hw : w ∈ thin δ n) : missing n w ∈ layers δ n :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (missing_le w)),(mem_filter.mp hw).2⟩
  rw [eventMass,← sum_fiberwise_of_maps_to sub]
  refine sum_congr rfl fun h hh => ?_
  have eq : (thin δ n).filter (fun w => missing n w = h) = layer n h := by
    apply Finset.ext
    intro w
    rw [mem_filter,layer,mem_filter,thin,mem_filter]
    refine ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,?_⟩,z.2⟩⟩
    rw [z.2]
    exact (mem_filter.mp hh).2
  rw [eq]
  rfl

private theorem vanishing (K : ℝ) :
    ∃ δ > (0:ℝ), Tendsto (fun n => ∑ h ∈ layers δ n,
      exp ((h:ℝ)*(K+(log h-log (size n))/8))) atTop (𝓝 0) := by
  let δ := exp (-8*(1+K))
  let f := fun (n h : ℕ) => if h ∈ layers δ n then
    exp ((h:ℝ)*(K+(log h-log (size n))/8)) else 0
  have point (h : ℕ) : Tendsto (fun n => f n h) atTop (𝓝 0) := by
    by_cases hh : h = 0
    · simp [hh,f,layers]
    have hp : (0:ℝ) < h := by positivity
    have t : Tendsto (fun n => (h:ℝ)*(K+(log h-log (size n))/8)) atTop atBot := by
      refine tendsto_atBot.mpr fun r => ?_
      filter_upwards [(tendsto_log_atTop.comp size_atTop).eventually
        (eventually_ge_atTop (log h + 8*(K-r/h)))] with n hn
      rw [mul_comm,← le_div_iff₀ hp]
      change _ ≤ log (size n) at hn
      linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_exp_atBot.comp t)
    · intro n; simp only [f]; split <;> positivity
    intro n; unfold f; simp only [Function.comp_apply]; split
    · exact le_rfl
    exact (exp_pos _).le
  have bd (n h : ℕ) : ‖f n h‖ ≤ (exp (-1))^h := by
    unfold f
    split
    next hh =>
      obtain ⟨hp,hu⟩ := (mem_filter.mp hh).2
      have t := log_le_log (show (0:ℝ) < h by positivity) hu
      rw [log_mul (exp_pos _).ne' (size_pos n).ne',log_exp] at t
      rw [Real.norm_of_nonneg (exp_pos _).le,← exp_natCast_mul, exp_le_exp]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg h)
    rw [norm_zero]; positivity
  have hsum := summable_geometric_of_lt_one (exp_pos (-1)).le
    (exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  have l := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0:ℝ))
    hsum point (Eventually.of_forall bd)
  rw [tsum_zero] at l
  refine ⟨δ,exp_pos _,l.congr fun n => ?_⟩
  rw [tsum_eq_sum (s := layers δ n) (fun h hh => by simp [f,hh])]
  exact sum_congr rfl fun h hh => by simp [f,hh]

theorem Endpoint.thin_limit (H : Endpoint J) (hb : 0 ≤ B) :
    ∃ δ > (0:ℝ), ∀ q : ℕ → ℝ, (∀ᶠ n in atTop, 3*log (size n)-B ≤ q n*gain J) →
      Tendsto (fun n => (covers J n).eventMass (q n) (thin δ n)) atTop (𝓝 0) := by
  obtain ⟨K,_,up⟩ := H.layer_bound hb
  obtain ⟨δ,hd,lim⟩ := vanishing K
  refine ⟨δ,hd,fun q hq => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => eventMass_nonneg ..) ?_
  filter_upwards [hq] with n hn
  rw [split_layers]
  apply sum_le_sum
  intro h hh
  obtain ⟨r,hp,_⟩ := mem_filter.mp hh
  exact up n _ hn _ hp (Nat.le_of_lt_succ (mem_range.mp r))

end IsingGraphCovers.Tetrahedron
