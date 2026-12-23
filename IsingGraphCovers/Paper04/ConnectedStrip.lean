module
public import IsingGraphCovers.Paper04.AxisDistance
public import IsingGraphCovers.Paper04.TiltedUpper

/-! The connected pressure is uniformly confined to the diamond interval
up to a vanishing error. Selection then excludes zeros along the entire axis. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Ensemble Real Filter Set Orbits Hidden Circuit
open scoped Classical Topology ENNReal

variable {J : ℝ} {n : ℕ}

theorem pressure_gain (J : ℝ) (w : Ω n) :
    (model J n).pressure w = P J + base.gain (couplings J) 0 (P J) w.val / size n := by
  change log (base.coverZ (couplings J) 0 w.val) / size n = _
  rw [Graph.gain,sub_div]
  change _ = P J + (_ - size n * P J / size n)
  rw [mul_div_cancel_left₀ _ (size_pos n).ne']
  ring

private theorem pressure_floor (H : Law J) (ht : 0 < tanh J) (hn : 1 ≤ n) (w : Ω n) :
    P J + value J * total n (profile w.val) ≤ (model J n).pressure w := by
  rw [pressure_gain,total,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (floor H ht (connected_no_section conn rank_ge (by omega : 1 < n+1) w.property))
      (size_pos n).le)

/-- The connected capacity bound costs at most one extra input. Taking
the decoding radius equal to the number of sheets kills the remaining tail. -/
theorem pressure_support (H : Law J) (h : Small E 3 J) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ w : Ω n, (model J n).pressure w ∈ Ioc (P J-δ) (P J+value J+δ) := by
  have hv : 0 < value J := aDia_pos h.pos
  have lim := ((tendsto_const_nhds (x := value J/2)).div_atTop size_atTop).add
    ((exp_decay (decay_pos h)).const_mul (2*(Fintype.card E:ℝ)))
  rw [mul_zero,add_zero] at lim
  filter_upwards [lim.eventually_lt_const hd,eventually_ge_atTop 2] with n small hn w
  have m := size_pos n
  constructor
  · have nn : 0 ≤ total n (profile w.val) := by unfold total; positivity
    exact lt_of_lt_of_le (by linarith [mul_nonneg hv.le nn]) (pressure_floor H h.pos (by omega) w)
  have b := gain_bound h (connected_no_section conn rank_ge (by omega : 1 < n+1) w.property)
    (by omega : 3 ≤ n+1)
  have cap := connected_capacity w.property (n+1)
  simp only [Fintype.card_fin] at cap
  have upper : (capacity base w.val (n+1) : ℝ) ≤ 2*size n+1 := by
    unfold size
    exact_mod_cast (by omega : capacity base w.val (n+1) ≤ 2*(n+1)+1)
  rw [pressure_gain]
  have g := b.trans (add_le_add (mul_le_mul_of_nonneg_left upper (half_pos hv).le) le_rfl)
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right g m.le)).trans
  change P J + (value J / 2 * (2*size n+1) +
    2*Fintype.card E*size n*exp (-decay J * size n)) / size n ≤ _
  rw [mul_comm (-decay J)]
  change value J/2 / size n + 2*Fintype.card E*exp (size n * -decay J) < δ at small
  field_simp at small ⊢
  linarith

theorem interval (H : Law J) (h : Small E 3 J) :
    SelectableInterval (model J) (P J) (P J + value J) := by
  have hv : 0 < value J := aDia_pos h.pos
  refine ⟨fun _ => pressure_support H h,?_⟩
  intro p hp δ hd η he
  let x := (p - P J) / value J
  have hx : x ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hp.1) hv,(div_lt_one hv).mpr (by linarith [hp.2])⟩
  have eq : value J*x = p - P J := mul_div_cancel₀ _ hv.ne'
  obtain ⟨y,hy⟩ := selectable H h.pos (local_bounds H h) hx
  filter_upwards [(hy _ (div_pos hd hv)).eventually_lt_const he,eventually_ge_atTop 1]
    with n small hn
  let _inst := Surfaces.connected_states conn rank_ge n
  have step (S : Finset (Ω n)) (hs : S ⊆ deviation J x (δ/value J) n) :
      (model J n).eventMass (order J n y) S < η :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => (prob_pos ..).le)) small
  refine ⟨order J n y,step _ ?_,step _ ?_⟩
  · intro w hw
    have lo := mem_Iic.mp ((model J n).mem_region.mp hw)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inl ?_⟩
    apply le_of_mul_le_mul_left _ hv
    rw [mul_sub,eq,mul_div_cancel₀ _ hv.ne']
    linarith [pressure_floor H h.pos hn w]
  intro w hw
  have hi := mem_Ioi.mp ((model J n).mem_region.mp hw)
  rw [pressure_gain] at hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inr ?_⟩
  rw [mul_comm (value J) (size n),← div_div]
  rw [le_div_iff₀ hv,mul_comm, mul_add,eq,mul_div_cancel₀ _ hv.ne']
  linarith

theorem zero_free (H : Law J) (h : Small E 3 J) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in atTop, ∀ z : ℂ, size n * |z.im| ≤ A → (model J n).replica z ≠ 0 := by
  let _inst : ∀ n, Nonempty (Ω n) := Surfaces.connected_states conn rank_ge
  exact (interval H h).strip hA

theorem nearest (H : Law J) (h : Small E 3 J) :
    Tendsto (fun n => ENNReal.ofReal (size n) * (model J n).axisDistance) atTop (𝓝 ⊤) :=
  axisDistance_escape fun _ => zero_free H h

end IsingGraphCovers.Tetrahedron.Diamond
