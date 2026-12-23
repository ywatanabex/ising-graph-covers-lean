module
public import IsingGraphCovers.Paper04.ProfileFloor

/-! Factorial prescription weights and the polynomial loss in the connected ensemble. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

def multiplicity (m : ℕ) (d : E → ℕ) : ℝ :=
  let h := m-count d
  (m.factorial:ℝ)^4 / (h.factorial:ℝ)^4 * ∏ e, ((h+d e).factorial:ℝ)/(d e).factorial

theorem ticket_exact (n : ℕ) (d : E → ℕ) :
    ((n+1).factorial:ℝ)^6 * exp (ticket n (-(2*log (size n))) d) = multiplicity (n+1) d := by
  have ef (k : ℕ) : exp (fac k) = (k.factorial:ℝ) := exp_log (by positivity)
  have ep (a : ℕ) (k : ℕ) : exp (a*fac k) = (k.factorial:ℝ)^a := by
    rw [exp_natCast_mul,ef]
  have e2 := ep 2 (n+1)
  have e4 := ep 4 (n+1-count d)
  norm_num only [Nat.cast_ofNat] at e2 e4
  simp only [ticket,add_neg_cancel,zero_mul,exp_add,exp_sub,exp_zero,exp_sum,ef,e2,e4,
    multiplicity]
  field_simp

theorem prescribed_lower (m : ℕ) (d : E → ℕ) (hd : count d + 2 ≤ m) :
    multiplicity m d * ((m-count d:ℕ):ℝ)^3 ≤ (population m d).card * (m:ℝ)^6 := by
  let h := m-count d
  have hh : 0 < h := by unfold h; omega
  have hm : 0 < m := by omega
  have bd (i) : h + d i ≤ m := by
    have := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
    change d i ≤ count d at this
    unfold h; omega
  have lo : multiplicity m d * ((h:ℝ)/m)^6 ≤ seedBound m h d := by
    simp only [seedBound,factor,prod_mul_distrib,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by unfold multiplicity; dsimp; positivity)
    have e : ((h:ℝ)/m)^6 = ∏ _ : E, (h:ℝ)/m := by simp [E,div_pow]
    rw [e]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast bd i)
  have t := lo.trans (population_lower m d hd)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)] at t
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < h^3 by positivity)
  change _ * (multiplicity m d * (h:ℝ)^3) ≤ _
  change multiplicity m d * (h:ℝ)^6 ≤ (h:ℝ)^3 * _ * _ at t
  linarith only [t]

theorem cell_card (n : ℕ) (d : E → ℕ) : (cell n d).card = (population (n+1) d).card := by
  apply card_bij (fun w _ => w.val)
  · intro w hw
    exact (mem_filter_univ _).mpr ⟨w.property,(mem_filter.mp hw).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro w hw
  obtain ⟨hc,he⟩ := (mem_filter.mp hw).2
  exact ⟨⟨w,hc⟩,(mem_filter_univ _).mpr he,rfl⟩

theorem zero_ratio (J : ℝ) (n : ℕ) (d : E → ℕ) :
    ratio J n 0 d =
      (↑(population (n+1) d).card:ℝ) / Fintype.card (Ω n) /
        exp (ticket n (-(2*log (size n))) d) := by
  let _inst := Surfaces.connected_states conn rank_ge n
  simp only [ratio,Ensemble.prob_zero,zero_mul,exp_zero,mul_one,sum_const,nsmul_eq_mul,
    cell_card,mul_one_div]

theorem ratio_floor (J : ℝ) (n : ℕ) (d : E → ℕ) (hd : count d + 2 ≤ n+1) :
    ((n+1-count d:ℕ):ℝ)^3 / size n^6 ≤ ratio J n 0 d := by
  let _inst := Surfaces.connected_states conn rank_ge n
  have hc : (Fintype.card (Ω n):ℝ) ≤ ((n+1).factorial:ℝ)^6 := by
    have u := Fintype.card_le_of_injective (fun w : Ω n => w.val) Subtype.val_injective
    rw [Wiring.count,Fintype.card_fin] at u
    exact_mod_cast u
  have hs := size_pos n
  rw [zero_ratio,← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (exp_pos _).le) (by positivity)) ?_
  rw [ticket_exact]
  exact prescribed_lower (n+1) d hd

theorem local_lower (J : ℝ) (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, exp (-(size n*ε)) ≤ ratio J n 0 (round n x) := by
  have pos := sub_pos.mpr hx.2
  filter_upwards [size_atTop.eventually (eventually_ge_atTop (2/(1-x))),
    grid_cost (show 0 < ε/6 by positivity)] with n hn hg
  have hs := size_pos n
  have hd : count (round n x) + 2 ≤ n+1 := by
    have r := (div_le_iff₀ hs).mp (rounded ⟨hx.1.le,hx.2.le⟩ n).2.1
    have k : (count (round n x):ℝ) + 2 ≤ size n := by
      linarith [(div_le_iff₀ pos).mp hn]
    unfold size at k
    exact_mod_cast k
  have hm : size n^6 ≤ exp (size n * ε) := by
    calc
      _ ≤ exp (size n*(ε/6)) ^ 6 := pow_le_pow_left₀ hs.le (by linarith) _
      _ = _ := by rw [← exp_natCast_mul]; norm_num; ring_nf
  have hh : (1:ℝ) ≤ ((n+1-count (round n x):ℕ):ℝ) := by
    exact_mod_cast (by omega : 1 ≤ n+1-count (round n x))
  apply le_trans _ (ratio_floor J n _ hd)
  rw [exp_neg,← one_div]
  exact div_le_div₀ (by positivity) (one_le_pow₀ hh) (by positivity) hm

end IsingGraphCovers.Tetrahedron.Diamond
