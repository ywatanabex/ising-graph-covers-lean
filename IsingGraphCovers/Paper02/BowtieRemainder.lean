module
public import IsingGraphCovers.Paper02.CircuitRemainder
public import IsingGraphCovers.Paper02.Triangles

/-! Part II, the residual estimate in the first bowtie window. Align the
four spokes with the identity. Both chord fixed sets are specified exactly.
The constants are independent of their sizes, locations and intersection. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Triangles
open Circuit Real Filter Finset Hidden
open scoped Classical

theorem bSeparated : Separated bowtie 3 := by
  have cases (C : Finset (Fin 6)) : IsCircuit bowtie C →
      C = {0,1,4} ∨ C = {2,3,5} := by
    revert C
    unfold IsCircuit
    decide
  intro C hc D hd i ha hb
  rcases cases C (mem_filter.mp (mem_filter.mp hc).1).2 with rfl|rfl <;>
    rcases cases D (mem_filter.mp (mem_filter.mp hd).1).2 with rfl|rfl
  · rfl
  · exact False.elim (disjoint_left.mp
      (show Disjoint ({0,1,4} : Finset (Fin 6)) {2,3,5} by decide) ha hb)
  · exact False.elim (disjoint_left.mp
      (show Disjoint ({0,1,4} : Finset (Fin 6)) {2,3,5} by decide) hb ha)
  rfl

def fixedInputs {m : ℕ} (F₁ F₂ : Finset (Fin m)) : Inputs (Fin 6) m :=
  univ.filter fun a => a.1 ∈ ({0,1,2,3} : Finset (Fin 6)) ∨
    (a.1 = 4 ∧ a.2 ∈ F₁) ∨ (a.1 = 5 ∧ a.2 ∈ F₂)

def prescribed {m : ℕ} (F₁ F₂ : Finset (Fin m)) :=
  univ.filter fun w : Wiring (Fin 6) m =>
    same bowtie w (fun _ => 1) = fixedInputs F₁ F₂

theorem mem_prescribed {m : ℕ} (w : Wiring (Fin 6) m) (F₁ F₂ : Finset (Fin m)) :
    w ∈ prescribed F₁ F₂ ↔
      (∀ e ∈ ({0,1,2,3} : Finset (Fin 6)), w e = 1) ∧
      (∀ i, w 4 i = i ↔ i ∈ F₁) ∧ (∀ i, w 5 i = i ↔ i ∈ F₂) := by
  rw [prescribed,mem_filter_univ]
  constructor
  · intro h
    have eq (e : Fin 6) (i : Fin m) := Finset.ext_iff.mp h (e,i)
    refine ⟨?_,fun i => ?_,fun i => ?_⟩
    · intro e he
      apply Equiv.ext
      intro i
      exact ((mem_filter.mp ((eq e i).mpr
        (mem_filter.mpr ⟨mem_univ _,Or.inl he⟩))).2).symm
    · have x := eq 4 i
      rw [same,mem_filter_univ] at x
      simpa [fixedInputs,eq_comm] using x
    · have x := eq 5 i
      rw [same,mem_filter_univ] at x
      simpa [fixedInputs,eq_comm] using x
  rintro ⟨tree,f,g⟩
  ext ⟨e,i⟩
  by_cases he : e ∈ ({0,1,2,3} : Finset (Fin 6))
  · simp only [same,fixedInputs,mem_filter_univ,tree _ he,he,true_or,iff_true]
    rfl
  have h : e = 4 ∨ e = 5 := by revert e; decide
  rcases h with rfl|rfl
  · rw [same,mem_filter_univ]
    simpa [fixedInputs,eq_comm] using f i
  · rw [same,mem_filter_univ]
    simpa [fixedInputs,eq_comm] using g i

private theorem on_sheet {m : ℕ} {w : Wiring (Fin 6) m} {i : Fin m} {A : Finset (Fin 6)}
    (he : CycleLift.IsEven bowtie A) (ha : A.card = 3) (fix : ∀ e ∈ A, w e i = i) :
    A ×ˢ ({i} : Finset (Fin m)) ∈ shortest (bowtie.lift w) 3 := by
  let C := A ×ˢ ({i} : Finset (Fin m))
  have size : C.card = 3 := by simp [C,ha]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,card_pos.mp (by omega : 0 < C.card),
    ?_,?_⟩,size⟩
  · rintro ⟨v,j⟩
    have count (f : Fin 6 → Fin 5) (k : Fin 6 → Fin m → Fin m)
        (hk : ∀ e ∈ A, k e i = i) :
        (C.filter fun a => (f a.1,k a.1 a.2) = (v,j)).card =
          if i = j then (A.filter fun e => f e = v).card else 0 := by
      have eq : (C.filter fun a => (f a.1,k a.1 a.2) = (v,j)) =
          (A.filter fun e => f e = v) ×ˢ (({i} : Finset (Fin m)).filter (· = j)) := by
        ext ⟨e,y⟩
        by_cases h : y = i
        · subst y
          by_cases a : e ∈ A
          · simp [C,a,hk e a]
          simp [C,a]
        simp [C,h,Ne.symm h]
      rw [eq]
      split <;> simp_all only [card_product,filter_singleton,ite_true,ite_false,card_singleton,
        card_empty,mul_one,mul_zero]
    unfold CycleLift.degree
    erw [count bowtie.src (fun _ x => x) (by intros; rfl),
      count bowtie.dst (fun e x => w e x) fix]
    split
    · exact he v
    simp
  intro D sub ne ev
  have inj : Set.InjOn (@Prod.fst (Fin 6) (Fin m)) D := by
    intro a ha b hb eq
    exact Prod.ext eq ((mem_singleton.mp (mem_product.mp (sub ha)).2).trans
      (mem_singleton.mp (mem_product.mp (sub hb)).2).symm)
  have low := base_girth bFrame.girth _ (ne.image _) (project_even D ev inj)
  exact (Finset.eq_of_subset_of_card_le sub (size.le.trans (low.trans card_image_le))).symm.subset

/-- The count includes both triangles when their common sheet lies in
both fixed sets. -/
theorem prescribed_count {m : ℕ} {w : Wiring (Fin 6) m} {F₁ F₂ : Finset (Fin m)}
    (h : w ∈ prescribed F₁ F₂) :
    (shortest (bowtie.lift w) 3).card = F₁.card + F₂.card := by
  let T : Finset (Fin 6) := {0,1,2,3}
  obtain ⟨tree,a,b⟩ := (mem_prescribed w F₁ F₂).mp h
  have ht (e) (he : e ∈ T) (i : Fin m) : w e i = i := by rw [tree e he]; rfl
  have inc := (routes (G := bowtie) (g := 3) (l := fun _ => 1)
    (fun e he i => (ht e he i).symm)).1
  have eq : chords bowtie w 3 T =
      ({4} : Finset (Fin 6)) ×ˢ F₁ ∪ ({5} : Finset (Fin 6)) ×ˢ F₂ := by
    apply Finset.Subset.antisymm
    · rintro ⟨e,i⟩ hi
      have fix : w e i = i := ((mem_filter.mp (inc hi)).2).symm
      obtain ⟨C,_,hc⟩ := mem_biUnion.mp hi
      have notin : e ∉ T := (mem_filter.mp hc).2
      have alt : e = 4 ∨ e = 5 := by revert notin; exact
        (by unfold T; decide : ∀ e : Fin 6, e ∉ T → e = 4 ∨ e = 5) e
      rcases alt with rfl|rfl
      · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton_self _,(a _).mp fix⟩)
      exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _,(b _).mp fix⟩)
    rintro ⟨e,i⟩ hi
    rw [chords,bFrame.fundamental]
    simp only [mem_union,mem_product,mem_singleton] at hi
    rcases hi with ⟨rfl,hi⟩|⟨rfl,hi⟩
    · refine mem_biUnion.mpr ⟨_,on_sheet (A := {0,1,4}) (i := i) (by decide) (by decide) ?_,
        mem_filter.mpr ⟨mem_product.mpr ⟨by dsimp only; decide,mem_singleton_self _⟩,
          by dsimp only [T]; decide⟩⟩
      intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · exact ht _ (by unfold T; decide) _
      · exact ht _ (by unfold T; decide) _
      exact (a _).mpr hi
    refine mem_biUnion.mpr ⟨_,on_sheet (A := {2,3,5}) (i := i) (by decide) (by decide) ?_,
      mem_filter.mpr ⟨mem_product.mpr ⟨by dsimp only; decide,mem_singleton_self _⟩,
          by dsimp only [T]; decide⟩⟩
    intro e he
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ht _ (by unfold T; decide) _
    · exact ht _ (by unfold T; decide) _
    exact (b _).mpr hi
  rw [← bFrame.fundamental,← chords_card bFrame.forest,eq,card_union_of_disjoint]
  · simp
  exact disjoint_left.mpr (by rintro ⟨e,i⟩; simp; grind)

/-- The logarithm of the conditional moment is sublinear uniformly on
the indicated range. Empty fibres are excluded only for normalization. -/
theorem bowtie_remainder :
    ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j,
      ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop,
        ∀ q ∈ Set.Icc 0 (2/cycleGain 3 J * log m), ∀ F₁ F₂ : Finset (Fin m),
          let U := prescribed F₁ F₂
          U.Nonempty →
            log ((∑ w ∈ U, exp (q * (bowtie.gain (fun _ => J) 0
                (Bethe.pressure bowtie 0 (fun _ => J)) w -
                (F₁.card + F₂.card : ℝ) * cycleGain 3 J))) / U.card) ∈
              Set.Icc 0 (B * (m:ℝ)^(1-δ)) := by
  obtain ⟨j,hj,b⟩ := small_interval_with (Fin 6) 3 8 (by norm_num)
  refine ⟨j,hj,?_⟩
  intro J hJ
  obtain ⟨h,small⟩ := b J hJ
  obtain ⟨δ,B,d,c,bd⟩ := bFrame.weighted bShort h small
  refine ⟨δ,B,d,c,?_⟩
  filter_upwards [bd] with m hM q hq F₁ F₂ U ne
  rw [sum_congr (s₁ := U) rfl (g := fun w => exp (q * remainder bowtie 3 J w))
    (fun w hw => by rw [remainder,prescribed_count (F₁ := F₁) (F₂ := F₂) hw,Nat.cast_add])]
  let W := fun w => if w ∈ U then (1:ℝ) else 0
  have hh := hM q hq W (by intro w; unfold W; split <;> norm_num) (by
    intro w hw
    have mem : w ∈ U := by by_contra hn; simp [W,hn] at hw
    refine ⟨fun _ => 1,fun e he i => ?_,fun u eq _ => ?_⟩
    · rw [(mem_prescribed w F₁ F₂).mp mem |>.1 e he]
      rfl
    have hu : u ∈ U := mem_filter.mpr ⟨mem_univ _,eq.symm.trans (mem_filter.mp mem).2⟩
    simp [W,mem,hu])
  simp only [W,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul] at hh
  have pos : (0:ℝ) < U.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have lo : 1 ≤ (∑ w ∈ U, exp (q * remainder bowtie 3 J w)) / U.card := by
    rw [le_div_iff₀ pos,one_mul]
    have aux := sum_le_sum (s := U) (fun w _ => one_le_exp_iff.mpr
      (mul_nonneg hq.1 (bSeparated.remainder_nonneg bFrame.girth h w)))
    simpa using aux
  refine ⟨log_nonneg lo,(log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one lo)).mpr ?_⟩
  rw [div_le_iff₀ pos,mul_comm _ (U.card:ℝ)]
  exact hh

end IsingGraphCovers.Triangles
