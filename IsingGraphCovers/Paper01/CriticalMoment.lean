module
public import IsingGraphCovers.Paper01.PressureLDP

/-! The limiting centered log moment at a moving critical power.
A maximizing window has subexponential cost at this power. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Ensemble.Count
open Real Filter Set
open scoped Topology
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  {B : ∀ n, Ensemble (n+1) (X n)} {r a pB : ℝ} {u : ∀ n, X n → ℝ}

private theorem reweight (H : Count B r a pB u) (n : ℕ) (q : ℝ) (i : X n) :
    exp ((B n).centered pB q) * (B n).prob q i =
      exp (size n * (q*a*u n i)) * (B n).prob 0 i := by
  have hp : 0 < (Fintype.card (X n):ℝ) := by exact_mod_cast Fintype.card_pos
  have hp' := (B n).total_pos q
  rw [centered,exp_sub,moment,exp_log (div_pos hp' hp),prob_zero,prob,weight,
    logZ_eq,H.pressure,show q * (((n+1:ℕ):ℝ) * (pB+a*u n i)) =
      q * ((n+1:ℕ):ℝ) * pB + size n * (q*a*u n i) by unfold size; ring,exp_add]
  field_simp

private theorem critical_window (H : Count B r a pB u)
    {n : ℕ} {q z t η : ℝ}
    (err : ∀ i ∈ band u n z, |q*a*u n i - t*z| ≤ η) :
    let F := exp ((B n).centered pB q) * (B n).eventMass q (band u n z)
    let P := (B n).eventMass 0 (band u n z)
    exp (size n * (t*z-η)) * P ≤ F ∧ F ≤ exp (size n * (t*z+η)) * P := by
  dsimp only [eventMass]
  simp only [Finset.mul_sum,H.reweight]
  constructor
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (size_pos n).le)) ((B n).prob_pos ..).le
    linarith [(abs_le.mp (err i hi)).1]
  · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (size_pos n).le)) ((B n).prob_pos ..).le
    linarith [(abs_le.mp (err i hi)).2]

theorem critical_moment (H : Count B r a pB u) {v : ℕ → ℝ} {y z : ℝ}
    (hv : Tendsto v atTop (𝓝 y)) (hz : z ∈ Icc (0:ℝ) 1)
    (best : ∀ x ∈ Icc (0:ℝ) 1, Rate.rate r (a*y) x ≤ Rate.rate r (a*y) z) :
    Tendsto (fun n => (B n).centered pB (r/a * log (size n) + v n) / size n)
      atTop (𝓝 (Rate.rate r (a*y) z)) := by
  let q := fun n => r/a * log (size n) + v n
  let c := tilt r a (a*y)
  have small : Tendsto (fun n => |q n-c n| * a) atTop (𝓝 0) := by
    have h := ((hv.sub_const y).abs.mul_const a)
    rw [sub_self,abs_zero,zero_mul] at h
    have eq (n : ℕ) : q n - c n = v n - y := by
      unfold q c tilt
      have ha := H.ha.ne'
      field_simp
      ring
    simp_rw [eq]
    exact h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let e := ε/6
  have he' : 0 < e := by unfold e; positivity
  filter_upwards [H.localCount _ he', H.compare_set (a*y) he',
    small.eventually_lt_const he', (tilt_error r (a*y)).eventually_lt_const he']
    with n hcnt hcmp hd ht
  let t := r * log (size n) + a*y
  let A := B n
  let W := band u n z
  let M := size n
  have hM : 0 < M := size_pos n
  have ct : c n*a = t := div_mul_cancel₀ _ H.ha.ne'
  have err (i) (hi : i ∈ W) : |q n*a*u n i - t*z| ≤ 2*e := by
    have d : |(q n-c n)*a*u n i| ≤ e := by
      rw [abs_mul,abs_mul,abs_of_pos H.ha,abs_of_nonneg (H.unit n i).1]
      exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) H.ha.le) (H.unit n i).2).trans hd.le
    have b : |t*(u n i-z)| ≤ e := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (abs_nonneg t)).trans ht.le
    rw [show q n*a*u n i - t*z = (q n-c n)*a*u n i + t*(u n i-z) by rw [← ct]; ring]
    exact (abs_add_le ..).trans (by linarith)
  obtain ⟨lower,upper⟩ := H.critical_window err
  have window : 1 ≤ exp (M*(2*e)) * A.eventMass (q n) W := by
    have h := hcmp z hz Finset.univ 0 fun i _ => sub_nonpos.mpr (best _ (H.unit n i))
    rw [mass_univ,zero_add] at h
    have h' := H.perturb n W (c n) (q n)
    rw [abs_sub_comm] at h'
    refine h.trans ((mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans ?_)
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ (A.eventMass_nonneg ..)
    apply exp_le_exp.mpr
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hM.le
  have formula : t*z + baseScore r n z = Rate.rate r (a*y) z := by
    unfold t baseScore Rate.rate; ring
  have lo : M * (Rate.rate r (a*y) z - 3*e) ≤ A.centered pB (q n) := by
    have l := (mul_le_mul_of_nonneg_left (hcnt z hz).1 (exp_pos _).le).trans lower
    have l' := l.trans (mul_le_of_le_one_right (exp_pos _).le (A.eventMass_le_one ..))
    rw [← exp_add,exp_le_exp,← mul_add] at l'
    rwa [show Rate.rate r (a*y) z - 3*e = t*z-2*e+(baseScore r n z-e) by linarith]
  have hi : A.centered pB (q n) ≤ M * (Rate.rate r (a*y) z + 5*e) := by
    have h := upper.trans (mul_le_mul_of_nonneg_left (hcnt z hz).2 (exp_pos _).le)
    apply exp_le_exp.mp
    calc
      _ ≤ exp (A.centered pB (q n)) * (exp (M*(2*e)) * A.eventMass (q n) W) :=
        le_mul_of_one_le_right (exp_pos _).le window
      _ = exp (M*(2*e)) * (exp (A.centered pB (q n)) * A.eventMass (q n) W) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (by
        rw [← exp_add,← exp_add,exp_le_exp]
        change M*(2*e) + (M*(t*z+2*e) + M*(baseScore r n z+e)) ≤ _
        rw [← mul_add,← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hM.le)
  rw [Real.dist_eq,abs_lt]
  change -ε < A.centered pB (q n)/M - _ ∧ A.centered pB (q n)/M - _ < ε
  have a₀ := (le_div_iff₀ hM).mpr ((mul_comm _ M).le.trans lo)
  have b₀ := (div_le_iff₀ hM).mpr (hi.trans (mul_comm M _).le)
  unfold e at a₀ b₀
  constructor <;> linarith

end IsingGraphCovers.Ensemble.Count
