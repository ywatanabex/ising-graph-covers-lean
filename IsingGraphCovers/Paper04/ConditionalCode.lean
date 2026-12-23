module
public import IsingGraphCovers.Paper01.HiddenMoment

/-! Conditional version of the Part I hidden-input estimate. Every shuffle
used in the injection must stay inside the prescribed family. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Finset
open scoped Topology Classical

variable {D K : Type} {m : ℕ} [Fintype D] [DecidableEq D] [Fintype K]

def admissible (A : Finset (Wiring D m)) (f : Reader D m K) (S : Inputs D m) (w : Wiring D m) :=
  Reads f S w ∧ ∀ u, Agree S w u → u ∈ A

variable (A₀ : Finset (Wiring D m))

theorem restricted_count (f : Reader D m K) (S : Inputs D m) :
    (univ.filter (admissible A₀ f S)).card * (∏ d, (slice S d).card.factorial) ≤
      A₀.card * Fintype.card K ^ S.card := by
  let A := {w : Wiring D m // admissible A₀ f S w}
  choose c hc using (fun w : A => w.property.1)
  let enc : A × Scramble S → ↥A₀ × (S → K) :=
    fun p => (⟨shuffle S p.1.val p.2,p.1.property.2 _ (outside S p.1.val p.2)⟩, c p.1)
  have inj : Function.Injective enc := by
    rintro ⟨w,p⟩ ⟨v,q⟩ he
    have h : shuffle S w.val p = shuffle S v.val q := congrArg (fun x => x.1.val) he
    have e : c w = c v := congrArg Prod.snd he
    have eq : w = v := by
      apply Subtype.ext
      funext d
      apply Equiv.ext
      intro i
      by_cases hi : (d,i) ∈ S
      · have x := hc w _ (outside S w.val p) ⟨(d,i),hi⟩
        rw [h,e] at x
        exact x.symm.trans (hc v _ (outside S v.val q) ⟨(d,i),hi⟩)
      have x := outside S w.val p d i hi
      rw [h] at x
      exact x.symm.trans (outside S v.val q d i hi)
    subst v
    have : p = q := by
      funext d
      apply Equiv.Perm.ofSubtype_injective
      exact mul_left_cancel (show w.val d * Equiv.Perm.ofSubtype (p d) =
        w.val d * Equiv.Perm.ofSubtype (q d) from congrFun h d)
    rw [this]
  have h := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun (α := ↥S),Fintype.card_coe] at h
  have hA : Fintype.card A = (univ.filter (admissible A₀ f S)).card :=
    Fintype.card_subtype _
  rw [hA,Fintype.card_coe] at h
  simpa only [Scramble,Fintype.card_pi,Fintype.card_perm,Fintype.card_coe] using h

private theorem fixed_bound (f : Reader D m K) (S : Inputs D m)
    {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    ((univ.filter (admissible A₀ f S)).card : ℝ) * x ^ S.card ≤
      (A₀.card : ℝ) * exp (Fintype.card D * (Fintype.card K * x / z)) *
        z ^ S.card := by
  let L : ℝ := Fintype.card K
  let A : ℝ := L*x/z
  have hA : 0 ≤ A := by unfold A L; positivity
  let P := ∏ d, ((slice S d).card.factorial:ℝ)
  have hp : 0 < P := prod_pos (fun d _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  have h : ((univ.filter (admissible A₀ f S)).card:ℝ) * P ≤
      (A₀.card:ℝ) * L ^ S.card := by
    unfold P L
    exact_mod_cast restricted_count A₀ f S
  have hfac : A^S.card ≤ exp (Fintype.card D * A) * P := by
    rw [← sum_slice S, ← Finset.prod_pow_eq_pow_sum,exp_natCast_mul]
    unfold P
    rw [← Finset.card_univ (α := D),← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with d

    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
      (pow_div_factorial_le_exp A hA _)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ((univ.filter (admissible A₀ f S)).card:ℝ) * P * x^S.card := by ring
    _ ≤ A₀.card * L ^ S.card * x ^ S.card :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (A₀.card:ℝ) * A^S.card * z^S.card := by
      unfold A
      rw [div_pow,mul_pow]
      field_simp
    _ ≤ (A₀.card:ℝ) * (exp (Fintype.card D * A) * P) * z^S.card := by
      gcongr
    _ = _ := by unfold A L; ring

/-- Summation over *all* possible hidden sets. z is a free positive parameter.
Taking z of order m^(-δ) converts a strict slope gap into a power saving. -/
theorem restricted_sum (f : Reader D m K) (F : Wiring D m → ℝ)
    {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z)
    (h : ∀ w, 0 < F w → ∃ S, admissible A₀ f S w ∧ F w ≤ x ^ S.card) :
    ∑ w, F w ≤ (A₀.card:ℝ) *
      exp (Fintype.card D * (Fintype.card K * x / z) + (Fintype.card D:ℝ) * m * z) := by
  let A := (A₀.card:ℝ) * exp (Fintype.card D * (Fintype.card K * x / z))
  have fpos (w : Wiring D m) (S : Inputs D m) :
      (0:ℝ) ≤ if admissible A₀ f S w then x^S.card else 0 := by split <;> positivity
  calc
    _ ≤ ∑ w, ∑ S : Inputs D m, if admissible A₀ f S w then x^S.card else 0 := by
      refine sum_le_sum fun w _ => ?_
      by_cases he : 0 < F w
      · obtain ⟨S,hS,hb⟩ := h w he
        exact le_trans (by simpa [hS] using hb) (single_le_sum
          (fun i _ => fpos w i) (mem_univ S))
      exact (le_of_not_gt he).trans (sum_nonneg fun i _ => fpos w i)
    _ ≤ ∑ S : Inputs D m, A * z^S.card := by
      rw [sum_comm]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact fixed_bound A₀ f S hx hz
    _ = A * (1+z) ^ Fintype.card (D × Fin m) := by
      rw [← Finset.mul_sum]
      have t := Finset.prod_one_add (f := fun _ : D × Fin m => z) Finset.univ
      simp only [prod_const,card_univ] at t
      rw [t]
      congr 2
    _ ≤ A * (exp z) ^ Fintype.card (D × Fin m) := by
      have ha : 0 ≤ A := by unfold A; positivity
      gcongr
      simpa [add_comm] using Real.add_one_le_exp z
    _ = _ := by
      rw [← exp_natCast_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,exp_add]
      unfold A
      ring

end IsingGraphCovers.Hidden
