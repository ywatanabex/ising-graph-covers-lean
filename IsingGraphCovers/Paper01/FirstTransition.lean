module
public import IsingGraphCovers.Paper01.ComponentEnvelope

/-! The first transition and global finite envelope. The connected input
is a zero upper rate on the diagonal below σ and loss of the zero growth rate above σ. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}
namespace Types
variable (T : Types I)

def critical (σ : ℝ) := min σ (sInf (range T.ratio))

def Boundary (σ : ℝ) : Prop :=
  0 < σ ∧ (∀ s ∈ Ioo (0:ℝ) σ, T.ZeroRate s) ∧
    ∀ t > σ, ∃ ε > (0:ℝ), ∃ᶠ N : ℕ in atTop,
      exp (ε*N*log N) ≤ T.B t N N

theorem positive_ratio (i : I) : 0 < T.ratio i :=
  div_pos (add_pos T.pos (one_div_pos.mpr (T.dp i))) (T.gain i)

theorem bounded : BddBelow (range T.ratio) :=
  ⟨0,by rintro _ ⟨i,rfl⟩; exact (T.positive_ratio i).le⟩

theorem profitable {t : ℝ} (i : I) : 0 < T.line t i ↔ T.ratio i < t := by
  rw [line,sub_pos,ratio,div_lt_iff₀ (T.gain i)]

theorem break_even {t : ℝ} (i : I) : T.line t i ≤ 0 ↔ t ≤ T.ratio i :=
  not_lt.symm.trans ((not_congr (T.profitable i)).trans not_lt)

variable {T} {σ : ℝ}

theorem Boundary.pos (H : T.Boundary σ) : 0 < T.critical σ := by
  let u := σ/2
  have hu : 0 < u := half_pos H.1
  obtain ⟨s,h1,h2⟩ := exists_between (show u < σ from half_lt_self H.1)
  obtain ⟨D,κ,hκ,bd⟩ := T.tail (H.2.1 s ⟨hu.trans h1,h2⟩) hu.le h1
  let S := insert T.one (T.small D)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image S T.ratio ⟨T.one,Finset.mem_insert_self ..⟩
  refine lt_min H.1 ((lt_min hu (T.positive_ratio j)).trans_le
    (le_csInf (show (range T.ratio).Nonempty from ⟨_,T.one,rfl⟩) ?_))
  rintro _ ⟨i,rfl⟩
  rcases le_or_gt (T.d i) D with h|h
  · exact (min_le_right ..).trans (hj _ (Finset.mem_insert_of_mem ((T.mem_small ..).mpr h)))
  exact (min_le_left ..).trans ((T.break_even i).mp (by linarith [bd u ⟨hu.le,le_rfl⟩ i h]))

theorem Boundary.all (H : T.Boundary σ) (P : Partition T) (gap : T.critical σ < σ) :
    ∃ S : Finset I, ∀ t ≥ (0:ℝ), ∃ v, T.Dominates t v S ∧ T.Leads t v ∧
      Tendsto (P.value t) atTop (𝓝 v) := by
  obtain ⟨u,hu,hu'⟩ := exists_between gap
  obtain ⟨s,hs,hs'⟩ := exists_between hu'
  have h : sInf (range T.ratio) < u :=
    (min_lt_iff.mp hu).resolve_left hu'.not_gt
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (csInf_lt_iff T.bounded (show (range T.ratio).Nonempty from ⟨_,T.one,rfl⟩)).mp h
  exact finite_diagram P (H.pos.trans hu) hs (H.2.1 s ⟨(H.pos.trans hu).trans hs,hs'⟩)
    j ((T.profitable j).mpr hj)

theorem diagonal (P : Partition T) {N : ℕ} (hn : 1 ≤ N) (t : ℝ) :
    T.B t N N ≤ P.Z t N N := by
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast hn)
  rw [P.point t N N hn]
  have h := Finset.single_le_sum (s := Finset.range N) (f := fun j =>
    ((N-j:ℕ):ℝ) * T.B t N (N-j) * P.Z t N j)
    (fun j _ => mul_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => (exp_pos _).le)) (P.pos ..).le)
    (Finset.mem_range.mpr (show 0 < N from hn))
  simpa only [Nat.sub_zero,P.zero,mul_one] using h

/-- Every tilt strictly above the threshold has positive growth on a subsequence. -/
theorem Boundary.above (H : T.Boundary σ) (P : Partition T) {t : ℝ}
    (ht : T.critical σ < t) :
    ∃ ε > (0:ℝ), ∃ᶠ N in atTop, ε ≤ P.value t N := by
  rcases min_lt_iff.mp ht with h|h
  · obtain ⟨ε,he,fr⟩ := H.2.2 t h
    refine ⟨ε,he,?_⟩
    apply Frequently.mono (fr.and_eventually (eventually_gt_atTop 1))
    rintro N ⟨hN,h1⟩
    have hp : 1 < (N:ℝ) := by exact_mod_cast h1
    rw [Partition.value,le_div_iff₀ (mul_pos (by linarith) (log_pos hp)),← mul_assoc]
    exact (le_log_iff_exp_le (P.pos ..)).mpr (hN.trans (diagonal P h1.le t))
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := (csInf_lt_iff T.bounded (show (range T.ratio).Nonempty from ⟨_,T.one,rfl⟩)).mp h
  have hp := (T.profitable i).mpr hi
  obtain ⟨C,lo⟩ := repeat_type P t i
  refine ⟨_,half_pos hp,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
    (half_pos hp)).eventually (eventually_ge_atTop C)] with N h1 h2
  have hn : 1 < (N:ℝ) := by exact_mod_cast h1
  have hz : 0 < (N:ℝ) := by linarith
  rw [Partition.value,le_div_iff₀ (mul_pos hz (log_pos hn))]
  change C ≤ T.line t i / 2 * log N at h2
  linarith [lo N h1.le,mul_le_mul_of_nonneg_right h2 hz.le]

theorem Boundary.start (H : T.Boundary σ) (P : Partition T) {t : ℝ}
    (ht : 0 ≤ t) (h : t < T.critical σ) : Tendsto (P.value t) atTop (𝓝 0) := by
  obtain ⟨s,hs,hs'⟩ := exists_between (h.trans_le (min_le_left ..))
  obtain ⟨v,⟨hv,_,top⟩,l⟩ := below P ht hs (H.2.1 _ ⟨ht.trans_lt hs,hs'⟩)
  suffices v = 0 by rwa [this] at l
  rcases top with he|⟨i,rfl⟩
  · exact he
  exact le_antisymm ((T.break_even i).mpr
    (h.le.trans ((min_le_right ..).trans (csInf_le T.bounded ⟨i,rfl⟩)))) hv

theorem Boundary.threshold (H : T.Boundary σ) (P : Partition T) :
    IsLUB {t | 0 ≤ t ∧ Tendsto (P.value t) atTop (𝓝 0)}
      (min σ (sInf (range T.ratio))) := by
  constructor
  · rintro t ⟨_,h⟩
    by_contra! bad
    obtain ⟨ε,he,fr⟩ := H.above P bad
    exact fr (h.eventually_lt_const he |>.mono fun _ h' => h'.not_ge)
  intro y hy
  by_contra! bad
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt H.pos bad)
  have pos := (max_lt_iff.mp hu).1
  exact (max_lt_iff.mp hu).2.not_ge (hy (show u ∈ {t | 0 ≤ t ∧
    Tendsto (P.value t) atTop (𝓝 0)} from ⟨pos.le,H.start P pos.le hu'⟩))

end Types
end IsingGraphCovers.PhaseDiagram
