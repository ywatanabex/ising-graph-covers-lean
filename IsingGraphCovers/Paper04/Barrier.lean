module
public import IsingGraphCovers.Paper04.All

/-! The exact entropy barrier. Comparing with a phase on the appropriate
side of the cut makes the upper estimate uniform in every real tilt. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Filter Set Ensemble
open scoped Topology
variable {J x y : ℝ}

def barrier (x y : ℝ) : ℝ :=
  Rate.rate 3 (Count.critical 3 x) 1 - Rate.rate 3 (Count.critical 3 x) y

theorem barrier_continuous (x : ℝ) : Continuous (barrier x) :=
  continuous_const.sub (Count.continuous_rate ..)

theorem Jump.optimal (H : Jump J x) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ barrier x y ∧ (barrier x y = 0 ↔ y = x ∨ y = 1) := by
  have eq : 3 + Count.critical 3 x = Phase.slope 3 x := by
    have : 1-x ≠ 0 := by linarith [H.small.2]
    rw [Count.critical,Phase.slope,H.equation]
    field_simp
    ring
  simp only [barrier,Rate.rate_eq_objective,eq,sub_nonneg,sub_eq_zero,eq_comm (a := Phase.objective _ _ 1)]
  exact Phase.two_maxima (by norm_num) H.small H.equation y hy

theorem Jump.positive (H : Jump J x) (hy : y ∈ Ioo x 1) : 0 < barrier x y :=
  lt_of_le_of_ne (H.optimal y ⟨H.small.1.le.trans hy.1.le,hy.2.le⟩).1
    (fun eq => ((H.optimal y ⟨H.small.1.le.trans hy.1.le,hy.2.le⟩).2.mp eq.symm).elim
      hy.1.ne' hy.2.ne)

theorem Jump.worst (H : Jump J x) :
    ∃ y ∈ Ioo x 1, 0 < barrier x y ∧ IsMaxOn (barrier x) (Icc x 1) y := by
  have hx : x < 1 := by linarith [H.small.2]
  obtain ⟨z,a,b⟩ := exists_between hx
  obtain ⟨y,hy,max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.le)
    (barrier_continuous x).continuousOn
  have pos := (H.positive (y := z) ⟨a,b⟩).trans_le (max (show z ∈ Icc x 1 from ⟨a.le,b.le⟩))
  have ne := mt (H.optimal y ⟨H.small.1.le.trans hy.1,hy.2⟩).2.mpr pos.ne'
  exact ⟨y,⟨lt_of_le_of_ne hy.1 (fun h => ne (.inl h.symm)),
    lt_of_le_of_ne hy.2 (fun h => ne (.inr h))⟩,pos,max⟩

def slab (J y d : ℝ) (n : ℕ) :=
  Finset.univ.filter fun w => |X J n w - y| ≤ d

/-- Uniform exponential exclusion of a set separated from both peaks. -/
theorem Law.exclude (H : Law J) (jump : Jump J x) {A : Set ℝ} [DecidablePred (· ∈ A)]
    {a z b ε : ℝ} (ha' : x < a) (hz : z < 1)
    (sub : A ⊆ Icc a z) (he : 0 < ε)
    (rate : ∀ v ∈ A, v ∈ Icc (0:ℝ) 1 → b + 2*ε ≤ barrier x v) :
    ∀ᶠ n in atTop, ∀ q : ℝ,
      (covers J n).eventMass q (Finset.univ.filter fun w => X J n w ∈ A) ≤
        exp (size n * (-b)) := by
  have ha := H.count.ha
  let k := Count.critical 3 x
  let q₀ := tilt 3 (gain J) k
  have hx : x ∈ Icc (0:ℝ) 1 := ⟨jump.small.1.le,by linarith [jump.small.2]⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have best (v) (hv : v ∈ Icc (0:ℝ) 1) :
      Rate.rate 3 k v ≤ Rate.rate 3 k 1 := sub_nonneg.mp (jump.optimal v hv).1
  have bx (v) (hv : v ∈ Icc (0:ℝ) 1) :
      Rate.rate 3 k v ≤ Rate.rate 3 k x :=
    (best v hv).trans_eq (sub_eq_zero.mp ((jump.optimal x hx).2.mpr (.inl rfl)))
  have ldp := H.count.fixed_offset k h1 best
  filter_upwards [ldp.upper _ _ rate ε he,H.count.peak_band h1 best he,
    H.count.peak_band hx bx he,width_vanish.eventually_lt_const
      (lt_min (sub_pos.mpr ha') (sub_pos.mpr hz))] with n hu hi lo hw q
  obtain ⟨hw₁,hw₂⟩ := lt_min_iff.mp hw
  have u := hu (Finset.univ.filter fun w => X J n w ∈ A) (fun _ h => (Finset.mem_filter.mp h).2)
  rcases le_total q (q₀ n) with le|le
  · refine (covers J n).upper_exp (D := 0) u lo ?_ (by linarith)
    intro i hi j hj
    apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
    rw [H.count.pressure,H.count.pressure,add_sub_add_left_eq_sub]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (by linarith [(sub (Finset.mem_filter.mp hi).2).1,
        (abs_le.mp (Finset.mem_filter.mp hj).2).2]) ha.le)
  refine (covers J n).upper_exp (D := 0) u hi ?_ (by linarith)
  intro i hi j hj
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le)
  rw [H.count.pressure,H.count.pressure,add_sub_add_left_eq_sub]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (by linarith [(sub (Finset.mem_filter.mp hi).2).2,
      (abs_le.mp (Finset.mem_filter.mp hj).2).1]) ha.le)

theorem Law.suppression (H : Law J) (jump : Jump J x) (hy : y ∈ Ioo x 1)
    {b : ℝ} (hb : b < barrier x y) :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop, ∀ q : ℝ,
      (covers J n).eventMass q (slab J y d n) ≤ exp (size n * (-b)) := by
  let ε := (barrier x y - b)/4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp ((barrier_continuous x).continuousAt (x := y)) ε he
  let d := min (ρ/2) (min ((y-x)/3) ((1-y)/3))
  have hd : 0 < d := lt_min (by positivity)
    (lt_min (by linarith [hy.1]) (by linarith [hy.2]))
  have d₁ : d ≤ ρ/2 := min_le_left ..
  have d₂ : d ≤ (y-x)/3 := (min_le_right ..).trans (min_le_left ..)
  have d₃ : d ≤ (1-y)/3 := (min_le_right ..).trans (min_le_right ..)
  have rate (v) (hv : v ∈ {z | |z-y| ≤ d}) (_ : v ∈ Icc (0:ℝ) 1) :
      b + 2*ε ≤ barrier x v := by
    change |v-y| ≤ d at hv
    have hh := h (show dist v y < ρ by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at hh
    unfold ε at *
    linarith [(abs_lt.mp hh).1]
  refine ⟨d,hd,?_⟩
  refine H.exclude jump (A := {z | |z-y| ≤ d}) (a := y-d) (z := y+d)
    (by linarith [hy.1]) (by linarith [hy.2]) ?_ he rate
  intro v hv
  obtain ⟨l,r⟩ := abs_le.mp (show |v-y| ≤ d from hv)
  exact ⟨by linarith,by linarith⟩

theorem Law.interior (H : Law J) (jump : Jump J x) {a z : ℝ}
    (ha : x < a) (haz : a ≤ z) (hz : z < 1) :
    ∃ b > (0:ℝ), ∀ᶠ n in atTop, ∀ q : ℝ,
      (covers J n).eventMass q (Finset.univ.filter fun w => X J n w ∈ Icc a z) ≤
        exp (size n * (-b)) := by
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr haz)
    (barrier_continuous x).continuousOn
  have hp := jump.positive (y := v) ⟨ha.trans_le hv.1,hv.2.trans_lt hz⟩
  refine ⟨barrier x v/2,by positivity,H.exclude jump ha hz (Set.Subset.refl _)
    (show 0 < barrier x v/4 by positivity) ?_⟩
  intro y hy _
  linarith [show barrier x v ≤ barrier x y from hmin hy]

end IsingGraphCovers.Tetrahedron
