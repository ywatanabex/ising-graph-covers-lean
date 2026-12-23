module
public import IsingGraphCovers.Paper04.FaceLimit

/-! The four-face lower estimate leaves only a one-sided residual bound. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ} {q : ℕ → ℝ}

/-- Only a one-sided bound, only near the interior maximizer. -/
def InteriorUpper (J x : ℝ) : Prop :=
  ∀ (u : ℕ → ℝ) (h : ℕ → ℕ),
    Tendsto (fun n => u n-reference J x n) atTop (𝓝 0) →
    Tendsto (fun n => share n (h n)) atTop (𝓝 x) →
    ∀ z > (4:ℝ), ∀ᶠ n in atTop,
      log (rest J (h n) (u n)) / exp (aTri (tanh J)*u n) < z

theorem Law.interior_lower (H : Law J) (ht : 0 < tanh J) (hx : x < 1)
    (hu : Tendsto (fun n => q n-reference J x n) atTop (𝓝 0))
    {h : ℕ → ℕ} (hh : Tendsto (fun n => share n (h n)) atTop (𝓝 x))
    {z : ℝ} (hz : z < 4) :
    ∀ᶠ n in atTop, z < log (rest J (h n) (q n)) / exp (aTri (tanh J)*q n) := by
  obtain ⟨b,lim,bd⟩ := H.triangle_lower ht hx hu hh
  have e := ((hu.add_const (offset J x)).const_mul (aTri (tanh J))).rexp
  rw [zero_add] at e
  have r := lim.div e (exp_pos _).ne'
  rw [lead,mul_div_cancel_right₀ _ (exp_pos _).ne'] at r
  filter_upwards [bd,r.eventually_const_lt hz] with n hn lt
  rw [Pi.div_apply,← normalize_triangle_weight H] at lt
  apply lt.trans_le
  apply (div_le_div_of_nonneg_right hn.2
    (div_pos (exp_pos _) (scale_pos J n)).le).trans
  rw [div_div_div_cancel_right₀ (scale_pos J n).ne']

theorem InteriorUpper.expansion (u : InteriorUpper J x) (H : Law J)
    (ht : 0 < tanh J) (hx : x < 1) : InteriorExpansion J x := by
  intro v h hv hh
  exact tendsto_order.mpr ⟨fun _ hz => H.interior_lower ht hx hv hh hz,u v h hv hh⟩

theorem Endpoint.first_correction_of_upper (H : Endpoint J) (j : Jump J x)
    (ht : 0 < tanh J) (hq : Exact J q) (u : InteriorUpper J x) :
    Tendsto (displacement J x q) atTop (𝓝 (coefficient J x)) :=
  H.first_correction j ht hq (u.expansion H.toLaw ht (by linarith [j.small.2]))

end IsingGraphCovers.Tetrahedron
