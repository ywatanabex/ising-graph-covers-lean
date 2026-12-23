module
public import IsingGraphCovers.Paper04.DiamondCount

/-! The polynomial grid of feasible colour counts and balanced rounding. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset

def grid (n : ℕ) : Finset (E → ℕ) :=
  (univ.image (fun d : E → Fin (n+2) => fun i => (d i).val)).filter (fun d => count d ≤ n+1)

theorem in_grid {n : ℕ} {d : E → ℕ} : d ∈ grid n ↔ count d ≤ n+1 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  have hi (i : E) : d i ≤ n+1 := le_trans
    (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)) h
  exact mem_image.mpr ⟨fun i => ⟨d i,Nat.lt_succ_of_le (hi i)⟩,mem_univ _,rfl⟩

theorem price {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ((grid n).card:ℝ) ≤ exp (size n * ε) := by
  filter_upwards [grid_cost (show 0 < ε/6 by positivity)] with n hn
  have h : (grid n).card ≤ (n+2)^6 := by
    refine (card_filter_le ..).trans (card_image_le.trans ?_)
    simp [E]
  calc
    _ ≤ (size n+1)^6 := by unfold size; exact_mod_cast h
    _ ≤ exp (size n*(ε/6)) ^ 6 := pow_le_pow_left₀ (by have := size_pos n; positivity) hn _
    _ = _ := by rw [← exp_natCast_mul]; norm_num; ring_nf

def round (n : ℕ) (x : ℝ) : E → ℕ := fun _ => ⌊size n*x/6⌋₊

theorem rounded {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    round n x ∈ grid n ∧ total n (round n x) ≤ x ∧
    x-total n (round n x) ≤ 6/size n ∧
    fractions n (round n x) = fun _ => total n (round n x)/6 := by
  have a := size_pos n
  have k : (count (round n x):ℝ) = 6*(⌊size n*x/6⌋₊:ℝ) := by
    simp [count,round,E]
  have e : total n (round n x) ≤ x := by
    rw [total,div_le_iff₀ a,k]
    linarith [Nat.floor_le (show 0 ≤ size n*x/6 by have := h.1; positivity)]
  have b := e.trans h.2
  rw [total,div_le_one a,size] at b
  refine ⟨in_grid.mpr (by exact_mod_cast b),e,?_,?_⟩
  · rw [total,k,le_div_iff₀ a,sub_mul,div_mul_cancel₀ _ a.ne']
    linarith [Nat.lt_floor_add_one (size n*x/6)]
  funext i
  rw [fractions,total,k]
  unfold round
  ring

theorem ideal {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 b)) :
    Tendsto (fun n => score (c n) (total n (round n (response b)))) atTop (𝓝 (maximum b)) := by
  let x := response b
  have hx := Set.Ioo_subset_Icc_self (response_mem b)
  have h : Tendsto (fun n => total n (round n x)) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n => x-6/size n) (h := fun _ => x)
      (by simpa using (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (6:ℝ))).div_atTop size_atTop))
      tendsto_const_nhds (fun n => by unfold x; linarith [(rounded hx n).2.2.1])
      (fun n => (rounded hx n).2.1)
  have e := ((score_continuous b).continuousAt.tendsto.comp h).add ((hc.sub_const b).mul h)
  rw [sub_self,zero_mul,add_zero] at e
  apply e.congr
  intro n
  simp only [Function.comp_apply,score]
  ring

theorem error_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, 18*(1+log (size n)) ≤ size n*ε := by
  have hs : Tendsto (fun n => log (size n) / size n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp size_atTop
  have h := (size_atTop.inv_tendsto_atTop.add hs).const_mul 18
  simp only [add_zero,mul_zero] at h
  filter_upwards [h.eventually_lt_const he] with n hn
  rw [mul_comm (size n),← div_le_iff₀ (size_pos n),mul_div_assoc,add_div,one_div]
  exact hn.le

end IsingGraphCovers.Tetrahedron.Diamond
