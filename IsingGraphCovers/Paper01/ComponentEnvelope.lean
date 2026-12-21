module
public import IsingGraphCovers.Paper01.ComponentLower

/-! The leading limit below the connected threshold. If some type is already
profitable there, a single finite set determines the envelope at all tilts. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}
namespace Types
variable (T : Types I)

def Leads (t v : ℝ) : Prop :=
  0 ≤ v ∧ (∀ i, T.line t i ≤ v) ∧ (v = 0 ∨ ∃ i, T.line t i = v)

def Dominates (t v : ℝ) (S : Finset I) : Prop :=
  0 ≤ v ∧ (∀ i ∈ S, T.line t i ≤ v) ∧ (v = 0 ∨ ∃ i ∈ S, T.line t i = v)

theorem choose (S : Finset I) (t : ℝ) : ∃ v, T.Dominates t v S := by
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,top⟩ := Finset.exists_max_image S (T.line t) h
    rcases le_total 0 (T.line t i) with a|a
    · exact ⟨_,a,top,.inr ⟨i,hi,rfl⟩⟩
    exact ⟨0,le_rfl,fun j hj => (top j hj).trans a,.inl rfl⟩
  exact ⟨0,le_rfl,fun j hj => (h ⟨j,hj⟩).elim,.inl rfl⟩

variable {T}
def Partition.value (P : Partition T) (t : ℝ) (N : ℕ) :=
  log (P.Z t N N) / (N * log N)

theorem converge (P : Partition T) {t s v : ℝ} (ht : 0 ≤ t) (h : T.ZeroRate s)
    (peak : T.Leads t v)
    (tail : ∃ D : ℕ, ∀ i, D < T.d i → (t-s)*T.Δ i ≤ v) :
    Tendsto (P.value t) atTop (𝓝 v) := by
  have low : ∃ D : ℝ, ∀ N : ℕ, 1 ≤ N →
      (v * log N - D)*N ≤ log (P.Z t N N) := by
    rcases peak.2.2 with rfl | ⟨i,rfl⟩
    · exact ⟨T.b,fun N _ => by
        simpa using (log_le_log (exp_pos _) (P.floor t ht N))⟩
    exact repeat_type P t i
  obtain ⟨D,lo⟩ := low
  have L := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 1,(L.const_mul_atTop (sub_pos.mpr ha)).eventually
      (eventually_gt_atTop D)] with N hn hn'
    have hp : 1 < (N:ℝ) := by exact_mod_cast hn
    have h0 : 0 < (N:ℝ) := by linarith
    rw [Partition.value,lt_div_iff₀ (mul_pos h0 (log_pos hp))]
    apply lt_of_lt_of_le _ (lo N hn.le)
    change D < (v-a)*log N at hn'
    linarith [mul_lt_mul_of_pos_right hn' h0]
  intro a ha
  obtain ⟨u,hu,hu'⟩ := exists_between ha
  obtain ⟨C,up⟩ := upper_slack P (sub_pos.mpr hu).le (h _ (sub_pos.mpr hu)) peak.2.1 tail
  filter_upwards [eventually_gt_atTop 1,(L.const_mul_atTop (sub_pos.mpr hu')).eventually
    (eventually_gt_atTop C)] with N hn hn'
  have hp : 1 < (N:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (N:ℝ) := by linarith
  rw [Partition.value,div_lt_iff₀ (mul_pos h0 (log_pos hp))]
  apply lt_of_le_of_lt (up N) _
  change C < (a-u)*log N at hn'
  linarith [mul_lt_mul_of_pos_right hn' h0]

theorem below (P : Partition T) {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) (h : T.ZeroRate s) :
    ∃ v, T.Leads t v ∧ Tendsto (P.value t) atTop (𝓝 v) := by
  obtain ⟨D,κ,hκ,bd⟩ := T.tail h ht hs
  obtain ⟨v,hv,top,eq⟩ := T.choose (T.small D) t
  have lead : T.Leads t v := by
    refine ⟨hv,fun i => ?_,eq.imp_right ?_⟩
    · rcases le_or_gt (T.d i) D with a|a
      · exact top i ((T.mem_small ..).mpr a)
      linarith [bd t ⟨ht,le_rfl⟩ i a]
    rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  exact ⟨v,lead,converge P ht h lead ⟨0,fun i _ =>
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (T.gain i).le).trans hv⟩⟩

/-- If the line of j is positive at u < s, all large component types
are below the tree up to u and strictly slower than j afterwards. -/
theorem finite_diagram (P : Partition T) {u s : ℝ} (hu : 0 < u) (hs : u < s)
    (h : T.ZeroRate s) (j : I) (hj : 0 < T.line u j) :
    ∃ S : Finset I, ∀ t ≥ (0:ℝ), ∃ v, T.Dominates t v S ∧ T.Leads t v ∧
      Tendsto (P.value t) atTop (𝓝 v) := by
  let δ := (s-u)*T.b/u
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hs) T.pos) hu
  obtain ⟨D,hD⟩ := T.slope h hδ
  have small (i) (hi : D < T.d i) : u*T.Δ i ≤ T.b := by
    apply le_of_mul_le_mul_left _ (hu.trans hs)
    have a : δ*u = (s-u)*T.b := by unfold δ; field_simp
    linarith [mul_le_mul_of_nonneg_left (hD i hi) hu.le]
  refine ⟨insert j (T.small D),fun t ht => ?_⟩
  obtain ⟨v,hv⟩ := T.choose (insert j (T.small D)) t
  have large (i) (hi : D < T.d i) : (t-u)*T.Δ i ≤ v := by
    rcases le_total t u with le|le
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (T.gain i).le).trans hv.1
    have a : T.Δ i ≤ T.Δ j := by
      apply le_of_mul_le_mul_left _ hu
      have z := hj
      unfold line fee at z
      linarith [small i hi,one_div_pos.mpr (T.dp j)]
    have h' := hv.2.1 j (Finset.mem_insert_self ..)
    unfold line at h' hj
    linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr le)]
  have lead : T.Leads t v := by
    refine ⟨hv.1,fun i => ?_,hv.2.2.imp_right ?_⟩
    · rcases le_or_gt (T.d i) D with a|a
      · exact hv.2.1 _ (Finset.mem_insert_of_mem ((T.mem_small ..).mpr a))
      unfold line fee
      linarith [small i a,large i a,one_div_pos.mpr (T.dp i)]
    rintro ⟨i,_,hi⟩
    exact ⟨i,hi⟩
  exact ⟨v,hv,lead,converge P ht h lead ⟨D,fun i hi =>
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hs.le t) (T.gain i).le).trans (large i hi)⟩⟩

end Types
end IsingGraphCovers.PhaseDiagram
