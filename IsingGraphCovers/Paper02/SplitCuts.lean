module
public import IsingGraphCovers.Paper02.Aligned

/-! Separate the fixed chords of the shortest circuits from all longer
circuits. Charge only the latter to the additional hidden inputs. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set Finset
open scoped Classical
variable {V E : Type} [Fintype E] [DecidableEq E] {G : Graph V E}
  {m g R : ℕ} {w : Wiring E m} {A F : Inputs E m}

theorem escape_cut (B : Finset (Inputs E m))
    (hd : ∀ C ∈ B, Detours G w R C ∧ ¬ C ⊆ A) :
    ∃ D, D ⊆ Aᶜ ∧ Hits D B ∧ Short G w R D := by
  let P := fun D => D ⊆ Aᶜ ∧ Hits D B
  have ne : (univ.filter P).Nonempty := by
    refine ⟨Aᶜ,mem_filter.mpr ⟨mem_univ _,Finset.Subset.refl _,fun C h => ?_⟩⟩
    obtain ⟨a,ha,hb⟩ := Finset.not_subset.mp (hd C h).2
    exact ⟨a,ha,Finset.mem_compl.mpr hb⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image _ Finset.card ne
  obtain ⟨sub,hit⟩ := (mem_filter.mp hD).2
  refine ⟨D,sub,hit,?_⟩
  intro a ha
  have bad : ¬ Hits (D.erase a) B := fun h =>
    (Finset.card_lt_card (erase_ssubset ha)).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_univ _,(erase_subset ..).trans sub,h⟩))
  unfold Hits at bad
  push Not at bad
  obtain ⟨C,hC,no⟩ := bad
  have uniq (b) (hb : b ∈ D) (hc : b ∈ C) : b = a := by
    by_contra h
    exact no b hc (mem_erase.mpr ⟨h,hb⟩)
  obtain ⟨b,hb,hb'⟩ := hit C hC
  exact (hd C hC).1.2 a (uniq b hb' hb ▸ hb) D uniq

theorem split_cuts (hg : 1 ≤ g) (hr : 1 ≤ R) (hf : F ⊆ A)
    (ht : ∀ a ∈ F, Route G w (F ∪ Aᶜ) g (G.src a.1,a.2) (G.dst a.1,w a.1 a.2))
    (B : Finset (Inputs E m)) (hd : ∀ C ∈ B, Detours G w R C ∧ ¬ C ⊆ A) :
    ∃ D, Hits D B ∧ F.card + D.card ≤ capacity G w (R*g) := by
  obtain ⟨D,sub,hit,decode⟩ := escape_cut B hd
  have dis : Disjoint F D :=
    disjoint_left.mpr fun a ha hb => Finset.mem_compl.mp (sub hb) (hf ha)
  have old (a) (ha : a ∈ F) := (ht a ha).weaken (union_subset_union (Finset.Subset.refl F) sub)
  have short : Short G w (R*g) (F ∪ D) := by
    intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact (old _ ha).mono (Nat.le_mul_of_pos_left _ hr)
    have route := decode a ha
    apply route.substitute
    rintro ⟨e,i⟩ hi
    by_cases h : (e,i) ∈ F
    · exact old _ h
    exact (Route.fwd (show (e,i) ∉ F ∪ D by simp [hi,h]) Route.stay :
      Route G w (F ∪ D) 1 _ _).mono hg
  exact ⟨D,hit,by simpa [card_union_of_disjoint dis] using short.le⟩
end IsingGraphCovers.Hidden

namespace IsingGraphCovers.Circuit
open Real Hidden CycleLift Finset
open scoped Classical
variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {m g R : ℕ} {w : Wiring E m} {T : Finset E} {t : ℝ}

theorem product_upper (G : Graph V E) (ht : 0 ≤ t) :
    gas G t ≤ exp (∑ C ∈ circuits G, log (1 + t^C.card)) := by
  choose! P hp hu hs using decompose G
  rw [exp_sum,prod_congr (s₁ := circuits G) rfl (g := fun C => 1+t^C.card)
    (fun C _ => exp_log (by positivity)),prod_one_add]
  refine Finset.sum_le_sum_of_injOn P ?_ ?_ ?_ (fun A _ _ => by positivity)
  · intro A ha B hb h
    exact (hu A (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun u : Finset (Finset E) => u.biUnion id) h).trans
        (hu B (mem_filter.mp hb).2))
  · intro U h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (hp A (mem_filter.mp ha).2)
  intro A ha
  rw [Finset.prod_pow_eq_pow_sum,hs A (mem_filter.mp ha).2]

def middle (G : Graph V E) (w : Wiring E m) (g R : ℕ) :=
  ((circuits (G.lift w)).filter fun C => C.card ≠ g).filter fun C => C.card ≤ R

omit [DecidableEq E] in
theorem middle_girth (hg : ForestBelow G g) :
    ∀ C ∈ middle G w g R, IsCircuit (G.lift w) C ∧ g+1 ≤ C.card := by
  intro C hc
  obtain ⟨h,hne⟩ := mem_filter.mp (mem_filter.mp hc).1
  have h := (mem_filter.mp h).2
  exact ⟨h,lt_of_le_of_ne (hg.lift w h) (Ne.symm hne)⟩

/-- Keep the contributions from length g and from the intermediate range
separate. Only the tail beyond the cutoff is discarded. -/
theorem product_middle (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2) (w : Wiring E m)
    (g R : ℕ) :
    gas (G.lift w) t ≤ exp ((shortest (G.lift w) g).card * log (1+t^g) +
      (∑ C ∈ middle G w g R, t^C.card) +
      Fintype.card E * (m:ℝ) * (2 * (alphabet E*t)^(R+1))) := by
  let ALL := circuits (G.lift w)
  let B := ALL.filter fun C => C.card ≠ g
  let M := B.filter fun C => C.card ≤ R
  let L := B.filter fun C => ¬ C.card ≤ R
  have hl' (C) (hc : C ∈ L) : IsCircuit (G.lift w) C ∧ R+1 ≤ C.card := by
    obtain ⟨h,hn⟩ := mem_filter.mp hc
    exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,lt_of_not_ge hn⟩
  have hL : Hits univ L := by
    intro C hC
    obtain ⟨a,ha⟩ := (hl' C hC).1.1
    exact ⟨_,ha,mem_univ a⟩
  have lp (U : Finset (Inputs E m)) :
      ∑ C ∈ U, log (1+t^C.card) ≤ ∑ C ∈ U, t^C.card :=
    sum_le_sum fun C _ => by linarith [log_le_sub_one_of_pos (show 0 < 1+t^C.card by positivity)]
  have hs : ∑ C ∈ shortest (G.lift w) g, log (1+t^C.card) =
      (shortest (G.lift w) g).card * log (1+t^g) := by
    rw [sum_congr rfl (g := fun _ => log (1+t^g)) (fun C hc => by rw [(mem_filter.mp hc).2]),
      sum_const,nsmul_eq_mul]
  refine (product_upper _ ht).trans (exp_le_exp.mpr ?_)
  rw [← sum_filter_add_sum_filter_not ALL (fun C => C.card = g),
    ← sum_filter_add_sum_filter_not B (fun C => C.card ≤ R)]
  unfold shortest at hs
  unfold ALL
  rw [hs,← add_assoc]
  apply add_le_add
  · exact add_le_add le_rfl (lp M)
  · simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using
      (lp L).trans (tail L _ ht ht' hl' hL)

theorem product_split (hg : ForestBelow G g) (ht : 0 ≤ t)
    (ht' : alphabet E*t ≤ 1/2) {D : Inputs E m} (hit : Hits D (middle G w g R)) :
    gas (G.lift w) t ≤ exp ((shortest (G.lift w) g).card * log (1+t^g) +
      D.card * (2*(alphabet E*t)^(g+1)) +
      Fintype.card E * (m:ℝ) * (2 * (alphabet E*t)^(R+1))) := by
  refine (product_middle ht ht' w g R).trans (exp_le_exp.mpr ?_)
  exact add_le_add (add_le_add le_rfl (tail _ _ ht ht' (middle_girth hg) hit)) le_rfl

theorem sharp_tail (F : Frame G T g) (hg : 1 ≤ g)
    (hesc : ∀ l : V → Equiv.Perm (Fin m),
      (∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) →
      ∀ C, IsCircuit (G.lift w) C → C.card ≠ g → ¬ C ⊆ same G w l)
    (hr : 1 ≤ R) (ht : 0 ≤ t) (ht' : alphabet E*t ≤ 1/2)
    (small : 2*(alphabet E*t)^(g+1) ≤ log (1+t^g)) :
    gas (G.lift w) t ≤ exp (log (1+t^g) * capacity G w (R*g) +
      Fintype.card E * (m:ℝ) * (2 * (alphabet E*t)^(R+1))) := by
  let M := middle G w g R
  obtain ⟨l,hl⟩ := F.align m w
  obtain ⟨hf,htree⟩ := routes (g := g) hl
  obtain ⟨D,hit,bd⟩ := split_cuts hg hr hf htree M (by
    intro C h
    obtain ⟨h,hR⟩ := mem_filter.mp h
    obtain ⟨h,hne⟩ := mem_filter.mp h
    have hc := (mem_filter.mp h).2
    exact ⟨detours hc hR,hesc l hl _ hc hne⟩)
  rw [chords_card F.forest,F.fundamental] at bd
  have hcap : ((shortest (G.lift w) g).card:ℝ) + D.card ≤ capacity G w (R*g) := by
    exact_mod_cast bd
  refine (product_split F.girth ht ht' hit).trans (exp_le_exp.mpr (add_le_add ?_ le_rfl))
  have hlog : 0 ≤ log (1+t^g) := log_nonneg (by simp [pow_nonneg ht])
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg _))).trans ?_
  rw [← add_mul,mul_comm _ ((capacity G w (R*g):ℝ))]
  exact mul_le_mul_of_nonneg_right hcap hlog
end IsingGraphCovers.Circuit
