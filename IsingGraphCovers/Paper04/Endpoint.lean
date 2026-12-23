module
public import IsingGraphCovers.Paper04.Macro
public import IsingGraphCovers.Paper04.Sheets

/-! Removing the one-sheet components leaves a uniform, strict pressure
deficit. The factor 5/8 is convenient because three times it is below two. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Circuit Restricted Finset Hidden Residual Ensemble Filter
open scoped Classical Topology
variable {J t : ℝ} {m n : ℕ}

private theorem compare_logs (ht : 0 < t) (hb : t ≤ 1/18) :
    aDia t + (12/100)*aTri t ≤ (5/8)*aK4 t := by
  have l := log_le_sub_one_of_pos (show 0 < (1+t^3)⁻¹ by positivity)
  rw [log_inv,inv_eq_one_div] at l
  have e : (19/20:ℝ)*t^3 ≤ aTri t := by
    have lo := (le_div_iff₀ (show (0:ℝ) < 1+t^3 by positivity)).mp
      (show 1-log (1+t^3) ≤ 1/(1+t^3) by linarith)
    have hi := pow_le_pow_left₀ ht.le hb 3
    unfold aTri
    nlinarith [mul_nonneg (pow_pos ht 3).le
      (show (0:ℝ) ≤ 1/19-t^3 by linarith)]
  have d : aDia t ≤ (2+1/18)*t^3 := by
    unfold aDia
    linarith [log_le_sub_one_of_pos (show 0 < 1+2*t^3+t^4 by positivity),
      mul_le_mul_of_nonneg_right hb (pow_pos ht 3).le]
  linarith [aK4_gt_four_aTri ht (by linarith),aTri_pos ht]

private theorem residual_gas {w : Wiring E m} (no : ¬ base.HasSheet w)
    (ht : 0 < t) (hb : t ≤ 1/18) (half : alphabet E*t ≤ 1/2)
    (small : 100*(alphabet E*t)^4 ≤ aTri t) :
    gas (base.lift w) t ≤ exp ((m:ℝ)*((5/8)*aK4 t)) := by
  let H := base.lift w
  obtain ⟨A,F,cover,_,cnt,cost⟩ := certificate no ht (by linarith)
  have count : (F.card:ℝ) ≤ 2*(m:ℝ) := by
    have h := cnt.trans (vertices H A).card_le_univ
    simp only [Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast (show F.card ≤ 2*m by omega)
  have prop (C) (hc : C ∈ outside H A) : IsCircuit H C ∧ 4 ≤ C.card := by
    obtain ⟨h,miss⟩ := mem_filter.mp hc
    have c := (mem_filter.mp h).2
    exact ⟨c,lt_of_le_of_ne (girth.lift w c)
      (fun e => miss (cover _ (mem_filter.mpr ⟨h,e.symm⟩)))⟩
  have hits : Hits univ (outside H A) := by
    intro C hC
    obtain ⟨a,ha⟩ := (prop _ hC).1.1
    exact ⟨a,ha,mem_univ _⟩
  have tailBound := tail (outside H A) _ ht.le half prop hits
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at tailBound
  refine (Restricted.upper H A ht.le).trans
    ((mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left count (aDia_pos ht).le,tailBound,
    mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left (compare_logs ht hb) (Nat.cast_nonneg (α := ℝ) m)]

structure Endpoint (J : ℝ) : Prop extends Law J where
  cap : ∀ {m : ℕ} (w : Wiring E m), ¬ base.HasSheet w →
    base.gain (couplings J) 0 (P J) w ≤ (m:ℝ)*((5/8)*gain J)

theorem endpoint : ∃ j > (0:ℝ), ∀ J ∈ Set.Ioc (0:ℝ) j, Endpoint J := by
  obtain ⟨a,ha,law⟩ := all_covers
  obtain ⟨b,hb,sm⟩ := small_interval_with E 3 100 (by norm_num)
  refine ⟨min a b,lt_min ha hb,fun J hJ =>
    ⟨law J ⟨hJ.1,hJ.2.trans (min_le_left ..)⟩,?_⟩⟩
  intro n w no
  obtain ⟨h,s⟩ := sm J ⟨hJ.1,hJ.2.trans (min_le_right ..)⟩
  have bd := h.bethe
  norm_num at bd
  have r := residual_gas no h.pos (by linarith) h.half s
  rw [← factor_cover,exp_le_exp] at r
  unfold couplings P
  rw [Bethe.tree_eq _ h.pos.le h.bethe]
  exact r

end IsingGraphCovers.Tetrahedron
