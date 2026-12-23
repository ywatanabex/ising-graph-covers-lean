module
public import IsingGraphCovers.Paper04.ConnectedTails

/-! The connected pressure and diamond fraction select the same analytic branch. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset

private theorem slopes (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    (∃ k > (0:ℝ), maximum (c+k) < maximum c+k*(response c+ε)) ∧
    ∃ k < (0:ℝ), maximum (c+k) < maximum c+k*(response c-ε) := by
  have a := (maximum_deriv c).tendsto_slope_zero
  simp only [smul_eq_mul,← div_eq_inv_mul] at a
  constructor
  · have b := (a.mono_left (nhdsGT_le_nhdsNE 0)).eventually_lt_const
      (show response c < response c+ε by linarith)
    obtain ⟨k,hk,h⟩ := ((show ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k from self_mem_nhdsWithin).and b).exists
    exact ⟨k,hk,by linarith [(div_lt_iff₀ hk).mp h]⟩
  have b := (a.mono_left (nhdsLT_le_nhdsNE 0)).eventually_const_lt
    (show response c-ε < response c by linarith)
  obtain ⟨k,hk,h⟩ := ((show ∀ᶠ k : ℝ in 𝓝[<] 0, k < 0 from self_mem_nhdsWithin).and b).exists
  exact ⟨k,hk,by linarith [(lt_div_iff_of_neg hk).mp h]⟩

variable {J y : ℝ} {v : ℕ → ℝ}

def deviation (J x ε : ℝ) (n : ℕ) :=
  univ.filter fun w : Ω n =>
    total n (profile w.val) ≤ x-ε ∨
      x+ε ≤ base.gain (couplings J) 0 (P J) w.val / (value J * size n)

/-- The two tails suffice because the pressure in diamond units is
pointwise at least the diamond fraction on every connected lift of size ≥ 2. -/
theorem concentration (H : Law J) (ht : 0 < tanh J) (bound : LocalBounds J)
    (hv : Tendsto v atTop (𝓝 y)) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (model J n).eventMass (order J n (v n))
      (deviation J (response (value J*y)) ε n)) atTop (𝓝 0) := by
  let x := response (value J*y)
  have a : 0 < value J := aDia_pos ht
  obtain ⟨⟨k,hk,up⟩,⟨l,hl,lo⟩⟩ := slopes (value J*y) he
  obtain ⟨b,hb,bound₁⟩ := small_tail H ht bound hv (1/value J) k _ up
  obtain ⟨c,hc,bound₂⟩ := small_tail H ht bound hv 0 l _ lo
  have lim := (exp_decay hb).add (exp_decay hc)
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · exact Eventually.of_forall fun n => by
      let _inst := Surfaces.connected_states conn rank_ge n
      exact eventMass_nonneg ..
  filter_upwards [bound₁,bound₂] with n hn hm
  let _inst := Surfaces.connected_states conn rank_ge n
  apply le_trans _ (add_le_add hn hm)
  unfold eventMass
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => (prob_pos ..).le)) (sum_nonneg fun _ _ => (prob_pos ..).le)
  intro w hw
  rw [mem_union]
  rcases (mem_filter.mp hw).2 with h|h
  · right
    apply (mem_filter_univ _).mpr
    simp only [observe,zero_mul,add_zero]
    exact mul_le_mul_of_nonpos_left h hl.le
  left
  apply (mem_filter_univ _).mpr
  have e : observe J (1/value J) n w / size n =
      base.gain (couplings J) 0 (P J) w.val / (value J * size n) := by
    unfold observe residue
    have := size_pos n
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h hk.le

theorem selectable (H : Law J) (ht : 0 < tanh J) (bound : LocalBounds J)
    {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ y : ℝ, ∀ ε > (0:ℝ), Tendsto (fun n => (model J n).eventMass (order J n y)
      (deviation J x ε n)) atTop (𝓝 0) := by
  obtain ⟨c,rfl⟩ := (show x ∈ Set.range response by rwa [response_range])
  refine ⟨c/value J,fun ε he => ?_⟩
  have h := concentration H ht bound (tendsto_const_nhds (x := c/value J)) he
  rwa [mul_div_cancel₀ _ (show 0 < value J from aDia_pos ht).ne'] at h

end IsingGraphCovers.Tetrahedron.Diamond
