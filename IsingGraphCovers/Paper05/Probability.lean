module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Tactic

/-! The samples in Paper V need not live on the same probability space.
Use this filter in `response_limit`, `simple_zero` and `nearest_limit`. -/
public section
noncomputable section
open Filter Topology MeasureTheory Set
namespace IsingGraphCovers.PaperV

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))

def highProbability : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n => P n {ω | (⟨n,ω⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => bot_le) (fun _ => measure_mono fun _ h h' => h (hst h'))
  inter_sets := by
    intro s t hs ht
    change Tendsto _ _ _ at hs ht
    have h := hs.add ht
    rw [zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    intro n
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
    tauto

theorem eventually_iff {p : (Σ n, Ω n) → Prop} :
    (∀ᶠ i in highProbability P, p i) ↔
      Tendsto (fun n => P n {ω | ¬p ⟨n,ω⟩}) atTop (𝓝 0) := Iff.rfl

instance [∀ n, IsProbabilityMeasure (P n)] : (highProbability P).NeBot := by
  apply Filter.neBot_iff.mpr
  intro he
  have h : ∀ᶠ _ in highProbability P, False := by simp [he]
  rw [eventually_iff] at h
  simp at h

theorem in_probability_iff {X : Type} [MetricSpace X] (f : (Σ n, Ω n) → X) (x : X) :
    Tendsto f (highProbability P) (𝓝 x) ↔
      ∀ ε > 0, Tendsto (fun n => P n {ω | ε ≤ dist (f ⟨n,ω⟩) x}) atTop (𝓝 0) := by
  simp only [Metric.tendsto_nhds, eventually_iff, not_lt]

theorem compact_convergence_iff {X : Type} [MetricSpace X] {U : Set ℂ} (ho : IsOpen U)
    (Q : (Σ n, Ω n) → ℂ → X) (F : ℂ → X) :
    TendstoLocallyUniformlyOn Q F (highProbability P) U ↔
      ∀ K ⊆ U, IsCompact K → ∀ ε > 0,
        Tendsto (fun n => P n {ω | ∃ z ∈ K, ε ≤ dist (F z) (Q ⟨n,ω⟩ z)}) atTop (𝓝 0) := by
  simp only [tendstoLocallyUniformlyOn_iff_forall_isCompact ho, Metric.tendstoUniformlyOn_iff,
    eventually_iff, not_forall, not_lt, exists_prop]

end IsingGraphCovers.PaperV
