module
public import IsingGraphCovers.Paper02.FreeChords
import all IsingGraphCovers.Paper01.LiftProjection

/-! Part II, edge sharing. The tree certificate says that the union of
the two circuits uses at most two chords. No constraint is placed on the
other chords, or on the number of vertices or the rank of the base. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Finset CycleLift Orbits Faces Residual Filter
open scoped Classical Topology
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} {J : ℝ}

theorem polynomial_threshold (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (U : RootedTree G) (h : Small E g J)
    (K : Finset (Chord U)) (S : Finset (Finset E)) (he : ∀ A ∈ S, IsEven G A)
    (hs : ∀ A ∈ S, ∀ d : Chord U, d.val ∈ A → d ∈ K)
    (hp : 1 < ∑ A ∈ S, (tanh J)^A.card) :
    tau G (fun _ => J) 0 (P G J) ≤ K.card / log (∑ A ∈ S, (tanh J)^A.card) := by
  have H := h.strict hc hr
  apply csSup_le
  · refine ⟨0,le_rfl,(leading_limit hc hr H le_rfl).mpr ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low_limit tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 1] with m hm
      have b := range_bound hc hr H le_rfl hm
      exact b.1.trans b.2.1
    filter_upwards [eventually_gt_atTop 1] with m hm
    simpa using (range_bound hc hr H le_rfl hm).2.2
  rintro t ⟨ht,hl⟩
  apply (le_div_iff₀ (log_pos hp)).mpr
  apply sub_nonpos.mp
  apply ge_of_tendsto ((leading_limit hc hr H ht).mp hl)
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact polynomial_floor U h ht K S he hs (one_pos.trans hp) hm

def pairGain (g s : ℕ) (J : ℝ) := log (1 + 2*tanh J^g + tanh J^(2*g-2*s))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem pair_strict (h : Small E g J) {s : ℕ} (hs : 0 < s) (hg : 0 < g) :
    2*cycleGain g J < pairGain g s J := by
  have ht := h.pos
  have hu : tanh J < 1 := by
    have hh := mul_le_mul_of_nonneg_right (Hidden.alphabet_ge E) ht.le
    linarith [h.half]
  unfold cycleGain pairGain
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← log_pow]
  apply log_lt_log (by positivity)
  have hl : tanh J^(2*g) < tanh J^(2*g-2*s) :=
    pow_lt_pow_right_of_lt_one₀ ht hu (by omega)
  rw [show tanh J^(2*g) = (tanh J^g)^2 by rw [mul_comm,pow_mul]] at hl
  norm_num
  linarith

theorem overlap_thresholds (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (U : RootedTree G) (h : Small E g J)
    {A B : Finset E} (ha : IsCircuit G A) (hb : IsCircuit G B)
    (ea : A.card = g) (eb : B.card = g) (hne : A ≠ B) (hi : (A ∩ B).Nonempty)
    (K : Finset (Chord U)) (hk : K.card ≤ 2)
    (hs : ∀ d : Chord U, d.val ∈ A ∪ B → d ∈ K) :
    let b := pairGain g (A ∩ B).card J
    tau G (fun _ => J) 0 (P G J) ≤ 2/b ∧ 2/b < 1/cycleGain g J ∧
      (2 < G.cycleRank → sigma G (fun _ => J) 0 (P G J) ≤ 2/b) := by
  let F := (A ∪ B) \ (A ∩ B)
  let S := ({∅,A,B,F} : Finset (Finset E))
  have fne : F.Nonempty := by
    obtain ⟨a,aa,ab⟩ := Finset.not_subset.mp (show ¬ A ⊆ B from
      fun h => hne (eq_of_subset_of_card_le h (eb.trans ea.symm).le))
    exact ⟨a,by simp [F,aa,ab]⟩
  have af : A ≠ F := by
    obtain ⟨e,he⟩ := hi
    exact fun h => (mem_sdiff.mp (show e ∈ F from h ▸ (mem_inter.mp he).1)).2 he
  have bf : B ≠ F := by
    obtain ⟨e,he⟩ := hi
    exact fun h => (mem_sdiff.mp (show e ∈ F from h ▸ (mem_inter.mp he).2)).2 he
  have ev : ∀ D ∈ S, IsEven G D := by
    intro D hd
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · intro v; simp [degree]
    · exact ha.2.1
    · exact hb.2.1
    exact strip ha.2.1 hb.2.1
  have sub : ∀ D ∈ S, ∀ d : Chord U, d.val ∈ D → d ∈ K := by
    intro D hd d he
    apply hs
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · simp at he
    · exact mem_union_left _ he
    · exact mem_union_right _ he
    exact (mem_sdiff.mp he).1
  have card : F.card = 2*g-2*(A ∩ B).card := by
    have := card_union_add_card_inter A B
    unfold F
    rw [card_sdiff_of_subset (show A ∩ B ⊆ A ∪ B from
      fun _ h => mem_union_left _ (mem_inter.mp h).1)]
    omega
  have eq : (∑ D ∈ S, tanh J^D.card) = 1+2*tanh J^g+tanh J^(2*g-2*(A ∩ B).card) := by
    simp [S,Ne.symm ha.1.ne_empty,Ne.symm hb.1.ne_empty,Ne.symm fne.ne_empty,hne,
      af,bf,ea,eb,card]
    ring
  have ht := h.pos
  have hp : 1 < ∑ D ∈ S, tanh J^D.card := by
    rw [eq]
    exact lt_add_of_lt_of_pos (lt_add_of_pos_right _ (by positivity)) (by positivity)
  have bd := polynomial_threshold hc hr U h K S ev sub hp
  rw [eq] at bd hp
  have ps := pair_strict h (card_pos.mpr hi) (ea ▸ card_pos.mpr ha.1)
  have pb := log_pos hp
  refine ⟨bd.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) pb.le),
    (div_lt_div_iff₀ pb h.gain_pos).mpr (by rw [one_mul]; exact ps),?_⟩
  intro rank
  rw [← eq] at hp
  have f := free_threshold hc hr U h K (hk.trans_lt rank) S ev sub hp
  rw [eq] at f
  exact f.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) pb.le)

theorem overlap_threshold (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (U : RootedTree G) (h : Small E g J)
    {A B : Finset E} (ha : IsCircuit G A) (hb : IsCircuit G B)
    (ea : A.card = g) (eb : B.card = g) (hne : A ≠ B) (hi : (A ∩ B).Nonempty)
    (K : Finset (Chord U)) (hk : K.card ≤ 2)
    (hs : ∀ d : Chord U, d.val ∈ A ∪ B → d ∈ K) :
    let b := pairGain g (A ∩ B).card J
    tau G (fun _ => J) 0 (P G J) ≤ 2/b ∧ 2/b < 1/cycleGain g J := by
  have b := overlap_thresholds hc hr U h ha hb ea eb hne hi K hk hs
  exact ⟨b.1,b.2.1⟩

end IsingGraphCovers.Circuit
