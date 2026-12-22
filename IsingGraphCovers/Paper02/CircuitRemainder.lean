module
public import IsingGraphCovers.Paper02.Packing
public import IsingGraphCovers.Paper02.WeightedInputs
import all IsingGraphCovers.Paper01.LiftProjection

/-! Compare the exact spin sum with the contribution from shortest
circuits. A rewiring away from aligned edges keeps every such circuit. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Finset Real Hidden CycleLift Filter
open scoped Classical

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    {G : Graph V E} {g m R : ℕ} {w u : Wiring E m} {T : Finset E}
    {J : ℝ}

theorem Separated.floor (sep : Separated G g) {t : ℝ} (ht : 0 ≤ t) :
    (1+t^g)^(shortest G g).card ≤ gas G t := by
  let S := shortest G g
  have dis {U : Finset (Finset E)} (sub : U ⊆ S) :
      Set.PairwiseDisjoint (U : Set (Finset E)) id := by
    intro C hc D hd ne
    exact disjoint_left.mpr fun a ha hb => ne (sep _ (sub hc) _ (sub hd) a ha hb)
  have ev (U : Finset (Finset E)) (sub : U ⊆ S) : IsEven G (U.biUnion id) := by
    induction U using Finset.induction_on with
    | empty => intro v; simp [degree]
    | @insert C U h ih =>
      obtain ⟨hc,hu⟩ := insert_subset_iff.mp sub
      have d : Disjoint C (U.biUnion id) := by
        refine disjoint_left.mpr fun a ha hb => ?_
        obtain ⟨D,hd,hb⟩ := mem_biUnion.mp hb
        exact h ((sep _ hc _ (hu hd) a ha hb).symm ▸ hd)
      have aux := strip (mem_filter.mp (mem_filter.mp hc).1).2.2.1 (ih hu)
      rw [Finset.disjoint_iff_inter_eq_empty.mp d,sdiff_empty] at aux
      rw [biUnion_insert]
      exact aux
  have recover (U : Finset (Finset E)) (su : U ⊆ S)
      (W : Finset (Finset E)) (sw : W ⊆ S) (e : U.biUnion id = W.biUnion id) : U ⊆ W := by
    intro C h
    obtain ⟨a,ha⟩ := (mem_filter.mp (mem_filter.mp (su h)).1).2.1
    have hw : a ∈ W.biUnion id := e ▸ mem_biUnion.mpr ⟨C,h,ha⟩
    obtain ⟨D,hd,hd'⟩ := mem_biUnion.mp hw
    rw [sep _ (su h) _ (sw hd) a ha hd']
    exact hd
  rw [← prod_const (s := shortest G g),prod_one_add (f := fun _ => t^g)]
  refine sum_le_sum_of_injOn (fun U => U.biUnion id) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro U hu W hw e
    exact Finset.Subset.antisymm (recover U (mem_powerset.mp hu) W (mem_powerset.mp hw) e)
      (recover W (mem_powerset.mp hw) U (mem_powerset.mp hu) e.symm)
  · intro A ha
    obtain ⟨U,hU,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,ev U (mem_powerset.mp hU)⟩
  intro U hU
  have sub := mem_powerset.mp hU
  rw [card_biUnion (dis sub)]
  simp only [id_eq]
  rw [sum_congr rfl (g := fun _ => g)
    (fun C hc => (mem_filter.mp (sub hc)).2),prod_pow_eq_pow_sum]

omit [Fintype E] [DecidableEq E] in
private theorem retained {C D : Inputs E m} (h : IsCircuit (G.lift w) C)
    (hu : Agree D w u) (hd : Disjoint C D) : IsCircuit (G.lift u) C := by
  have ev (A) (sub : A ⊆ C) : IsEven (G.lift u) A ↔ IsEven (G.lift w) A := by
    unfold IsEven degree
    apply forall_congr'
    intro v
    have eq : (A.filter fun a => (G.lift u).dst a = v) =
        A.filter fun a => (G.lift w).dst a = v := by
      apply filter_congr
      rintro ⟨e,i⟩ ha
      simp [Graph.lift,hu e i (disjoint_left.mp hd (sub ha))]
    rw [eq]
    rfl
  exact ⟨h.1,(ev C (Finset.Subset.refl _)).mpr h.2.1,
    fun A ha ne he => h.2.2 A ha ne ((ev A ha).mp he)⟩

private theorem retain_family (F : Frame G T g) {l : V → Equiv.Perm (Fin m)}
    (hl : ∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) {D : Inputs E m}
    (sub : D ⊆ (same G w l)ᶜ) (hu : Agree D w u) :
    shortest (G.lift w) g ⊆ shortest (G.lift u) g := by
  intro C hc
  obtain ⟨h,eq⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,retained (mem_filter.mp h).2 hu ?_⟩,eq⟩
  refine disjoint_left.mpr fun a ha hd => mem_compl.mp (sub hd) ?_
  by_cases ht : a.1 ∈ T
  · exact mem_filter.mpr ⟨mem_univ _,hl _ ht _⟩
  apply (routes (g := g) hl).1
  rw [chords,F.fundamental]
  exact mem_biUnion.mpr ⟨C,hc,mem_filter.mpr ⟨ha,ht⟩⟩

theorem Frame.protect (F : Frame G T g) (allShort : ∀ A, IsCircuit G A → A.card = g)
    (w : Wiring E m) (R : ℕ) {l : V → Equiv.Perm (Fin m)}
    (hl : ∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) :
    ∃ D, Hits D (middle G w g R) ∧ Reads (reader R) D w ∧
      ∃ v, Avoid D v w ∧ ∀ u, Agree D w u → Avoid D v u →
        same G w l = same G u l ∧ shortest (G.lift w) g = shortest (G.lift u) g := by
  obtain ⟨D,sub,hit,decode⟩ := escape_cut (G := G) (w := w) (R := R)
    (A := same G w l) (middle G w g R) (by
      intro C h
      obtain ⟨h,hR⟩ := mem_filter.mp h
      obtain ⟨h,ne⟩ := mem_filter.mp h
      have he := (mem_filter.mp h).2
      refine ⟨detours he hR,fun heq => ?_⟩
      obtain ⟨c,size,_⟩ := single_projection (l := l) he
        (fun a ha => (mem_filter.mp (heq ha)).2)
      exact ne (size.symm.trans (allShort _ c)))
  let v : Wiring E m := fun e => (l (G.src e)).trans (l (G.dst e)).symm
  have av (z : Wiring E m) : Avoid D v z ↔ D ⊆ (same G z l)ᶜ := by
    have eq (e : E) (i : Fin m) :
        z e i = v e i ↔ l (G.src e) i = l (G.dst e) (z e i) := by
      simp [v,Equiv.eq_symm_apply,eq_comm]
    constructor
    · rintro h ⟨e,i⟩ hi
      exact mem_compl.mpr fun a => h e i hi ((eq e i).mpr (mem_filter.mp a).2)
    exact fun h e i hi he => mem_compl.mp (h hi) (mem_filter.mpr ⟨mem_univ _,(eq e i).mp he⟩)
  refine ⟨D,hit,decode.reads,v,(av _).mpr sub,fun u hu au =>
    ⟨?_,Finset.Subset.antisymm (retain_family F hl sub hu) ?_⟩⟩
  · ext ⟨e,i⟩
    by_cases hi : (e,i) ∈ D
    · exact iff_of_false (mem_compl.mp (sub hi)) (mem_compl.mp ((av _).mp au hi))
    simp only [same,mem_filter,hu e i hi]
  have tree (e) (he : e ∈ T) (i) : l (G.src e) i = l (G.dst e) (u e i) := by
    have hx : (e,i) ∉ D := fun hd => mem_compl.mp (sub hd)
      (mem_filter.mpr ⟨mem_univ _,hl e he i⟩)
    rw [hu e i hx,hl e he]
  exact retain_family F tree ((av _).mp au) (fun d i h => (hu d i h).symm)

variable [Fintype V]

/-- The excess over the contribution from the shortest circuits. -/
def remainder (G : Graph V E) (g : ℕ) (J : ℝ) (w : Wiring E m) :=
  G.gain (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) w -
    (shortest (G.lift w) g).card * cycleGain g J

theorem Separated.remainder_nonneg (sep : Separated G g) (hg : ForestBelow G g)
    (h : Small E g J) (w : Wiring E m) : 0 ≤ remainder G g J w := by
  rw [remainder,sub_nonneg,Bethe.tree_eq _ h.pos.le h.bethe,← exp_le_exp,
    factor_cover,exp_natCast_mul,cycleGain,exp_log (by have := h.pos; positivity)]
  exact (sep.lift hg w).floor h.pos.le

theorem remainder_le (hg : ForestBelow G g) (h : Small E g J)
    {D : Inputs E m} (hit : Hits D (middle G w g R)) :
    remainder G g J w ≤ D.card * (2*(alphabet E*tanh J)^(g+1)) +
      2 * Fintype.card E * m * exp (-(-log (alphabet E*tanh J)) * R) := by
  have b := product_split hg h.pos.le h.half hit
  rw [← factor_cover,exp_le_exp] at b
  rw [remainder,Bethe.tree_eq _ h.pos.le h.bethe,sub_le_iff_le_add',← add_assoc]
  apply b.trans
  apply add_le_add le_rfl
  have up := mul_pos (show 0 < alphabet E by linarith [alphabet_ge E]) h.pos
  rw [neg_neg,mul_comm (log _),exp_natCast_mul,exp_log up]
  have aux := pow_le_pow_of_le_one up.le (show alphabet E*tanh J ≤ 1 by linarith [h.half])
    (Nat.le_succ R)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ (Fintype.card E:ℝ)*m)).trans_eq (by ring)

/-- The weight may depend on the precise family of shortest lifted
circuits, or on the full set of matches for prescribed tree labels. -/
theorem Frame.weighted (F : Frame G T g) (allShort : ∀ A, IsCircuit G A → A.card = g)
    (h : Small E g J) (small : 8*(alphabet E*tanh J)^(g+1) ≤ cycleGain g J) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q ∈ Set.Icc 0 (2/cycleGain g J * log n), ∀ W : Wiring E n → ℝ,
      (∀ w, 0 ≤ W w) →
      (∀ w, 0 < W w → ∃ l : V → Equiv.Perm (Fin n),
        (∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) ∧
        ∀ u, same G w l = same G u l →
          shortest (G.lift w) g = shortest (G.lift u) g → W w = W u) →
      ∑ w, exp (q * remainder G g J w) * W w ≤
        (∑ w, W w) * exp (B * (n:ℝ)^(1-δ)) := by
  have pos := h.gain_pos
  have up := mul_pos (show 0 < alphabet E by linarith [alphabet_ge E]) h.pos
  have hc := neg_pos.mpr (log_neg up (h.half.trans_lt (by norm_num)))
  obtain ⟨δ,B,p,b,bd⟩ := weighted_uniform E hc
    (show 0 ≤ 2/cycleGain g J * (2*Fintype.card E) by positivity) 0
  refine ⟨δ,B,p,b,?_⟩
  filter_upwards [bd,eventually_ge_atTop 1] with n hn hn' q hq W nn weight
  refine hn _ W nn ?_
  intro w hw R _
  obtain ⟨l,hl,eq⟩ := weight w (pos_of_mul_pos_right hw (exp_pos _).le)
  obtain ⟨D,hit,decode,v,av,sub⟩ := F.protect allShort w R hl
  refine ⟨D,decode,v,av,fun u hu au => mul_le_mul (exp_le_exp.mpr ?_)
    (eq u (sub u hu au).1 (sub u hu au).2).le (nn w) (exp_pos _).le⟩
  have cost : q * (2*(alphabet E*tanh J)^(g+1)) ≤ 1/2 * log n := by
    refine (mul_le_mul_of_nonneg_right hq.2 (by positivity)).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (log_nonneg (by exact_mod_cast hn'))
    rw [div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith
  refine (mul_le_mul_of_nonneg_left (remainder_le F.girth h hit) hq.1).trans ?_
  rw [mul_add,mul_left_comm q (D.card:ℝ)]
  apply add_le_add
  · rw [mul_comm (D.card:ℝ)]
    exact mul_le_mul_of_nonneg_right cost (by positivity)
  exact (mul_le_mul_of_nonneg_right hq.2 (by positivity)).trans_eq (by ring)

end IsingGraphCovers.Circuit
