module
public import IsingGraphCovers.Paper01.HiddenMoment
public import IsingGraphCovers.Paper02.Avoidance

/-! A weighted variant of the hidden-input count. Only the comparison
with rewired images is needed. This permits conditioning on any collection
of entries that the recovery routes never hide. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Finset Real Filter
open scoped Topology Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Fintype K] {m : ℕ}

private theorem charge (f : Reader D m K) (S : Inputs D m)
    (F H : Wiring D m → ℝ) (U : Finset (Wiring D m)) {t : ℝ} (ht : 0 ≤ t)
    (hh : ∀ w, 0 ≤ H w) (read : ∀ w ∈ U, Reads f S w)
    (bd : ∀ w ∈ U, ∃ v, Avoid S v w ∧ ∀ u, Agree S w u → Avoid S v u → F w ≤ t*H u) :
    (∑ w ∈ U, F w) * ∏ d, ((slice S d).card.factorial:ℝ) ≤
      (∑ u, H u) * (2*Fintype.card K:ℝ)^S.card * t := by
  let A := ↥U
  choose c hc using (fun w : A => read w w.property)
  choose v hv ub using (fun w : A => bd w w.property)
  let rep (w : A) := repaired (S := S) (v w) w.val
  let enc : A × Scramble S → Wiring D m × (S → Bool) × (S → K) :=
    fun p => (shuffle S p.1.val (rep p.1 p.2).1, (rep p.1 p.2).2, c p.1)
  have inj : Function.Injective enc := by
    rintro ⟨w,p⟩ ⟨v,q⟩ he
    have h : shuffle S w.val (rep w p).1 = shuffle S v.val (rep v q).1 := congrArg Prod.fst he
    have bits : (rep w p).2 = (rep v q).2 := congrArg (fun a => a.2.1) he
    have e : c w = c v := congrArg (fun a => a.2.2) he
    have eq : w = v := by
      apply Subtype.ext
      funext d
      apply Equiv.ext
      intro i
      by_cases hi : (d,i) ∈ S
      · have x := hc w _ (outside S w.val (rep w p).1) ⟨(d,i),hi⟩
        rw [h,e] at x
        exact x.symm.trans (hc v _ (outside S v.val (rep v q).1) ⟨(d,i),hi⟩)
      have x := outside S w.val (rep w p).1 d i hi
      rw [h] at x
      exact x.symm.trans (outside S v.val (rep v q).1 d i hi)
    subst v
    have : p = q := by
      apply repaired_injective _ w.val
      apply Prod.ext _ bits
      funext d
      apply Equiv.Perm.ofSubtype_injective
      exact mul_left_cancel (show w.val d * Equiv.Perm.ofSubtype ((rep w p).1 d) =
        w.val d * Equiv.Perm.ofSubtype ((rep w q).1 d) from congrFun h d)
    rw [this]
  have e : ∑ p : A × Scramble S, F p.1.val ≤
      ∑ p : Wiring D m × (↥S → Bool) × (↥S → K), t * H p.1 := by
    apply sum_le_sum_of_injOn enc inj.injOn (subset_univ _)
    · intro p _
      exact ub p.1 _ (outside S p.1.val (rep p.1 p.2).1) (repaired_avoids (hv p.1) p.2)
    exact fun p _ _ => mul_nonneg ht (hh _)
  have eq : (Fintype.card (Scramble S) : ℝ) = ∏ d, ((slice S d).card.factorial:ℝ) := by
    simp only [Scramble,Fintype.card_pi,Fintype.card_perm,Fintype.card_coe,Nat.cast_prod]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,Fintype.card_fun,
    Fintype.card_coe,Nat.cast_pow,Fintype.card_bool,Nat.cast_ofNat,← mul_sum,eq] at e
  unfold A at e
  rw [sum_subtype U (fun x => Iff.rfl : ∀ x, x ∈ U ↔ x ∈ U)]
  simpa only [mul_comm,mul_left_comm,mul_assoc,mul_pow] using e

theorem weighted_bound (f : Reader D m K) (F H : Wiring D m → ℝ)
    {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hh : ∀ w, 0 ≤ H w)
    (h : ∀ w, 0 < F w → ∃ S, Reads f S w ∧
      ∃ v, Avoid S v w ∧ ∀ u, Agree S w u → Avoid S v u → F w ≤ x ^ S.card * H u) :
    ∑ w, F w ≤ (∑ u, H u) *
      exp (Fintype.card D * (2*Fintype.card K * x / z) + (Fintype.card D:ℝ) * m * z) := by
  let a := 2*Fintype.card K*x/z
  let A := (∑ u, H u) * exp (Fintype.card D * a)
  let U (S : Inputs D m) := univ.filter fun w => 0 < F w ∧ Reads f S w ∧
    ∃ v, Avoid S v w ∧ ∀ u, Agree S w u → Avoid S v u → F w ≤ x ^ S.card * H u
  have hn := sum_nonneg (s := univ) (fun u _ => hh u)
  have pos : 0 ≤ A := mul_nonneg hn (exp_pos _).le
  calc
    _ ≤ ∑ w, ∑ S : Inputs D m, if w ∈ U S then F w else 0 := by
      refine sum_le_sum fun w _ => ?_
      have nn (S) (_ : S ∈ (univ : Finset (Inputs D m))) :
          0 ≤ if w ∈ U S then F w else 0 := by
        split
        next hu => exact (mem_filter.mp hu).2.1.le
        exact le_rfl
      by_cases he : 0 < F w
      · obtain ⟨S,r,v,av,b⟩ := h w he
        have mem : w ∈ U S := mem_filter.mpr ⟨mem_univ _,he,r,v,av,b⟩
        simpa only [ite_eq_left mem] using single_le_sum nn (mem_univ S)
      exact (le_of_not_gt he).trans (sum_nonneg nn)
    _ ≤ ∑ S : Inputs D m, A*z^S.card := by
      rw [sum_comm]
      refine sum_le_sum fun S _ => ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      have c := charge f S F H (U S) (pow_nonneg hx S.card) hh
        (fun _ hu => (mem_filter.mp hu).2.2.1) (fun _ hu => (mem_filter.mp hu).2.2.2)
      let P := ∏ d, ((slice S d).card.factorial:ℝ)
      have hp : 0 < P := prod_pos (fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      have ha : 0 ≤ a := by unfold a; positivity
      have fact : a^S.card ≤ exp (Fintype.card D * a) * P := by
        rw [← sum_slice S, ← Finset.prod_pow_eq_pow_sum,exp_natCast_mul]
        unfold P
        rw [← Finset.card_univ (α := D),← Finset.prod_const, ← Finset.prod_mul_distrib]
        gcongr with d
        exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp
          (pow_div_factorial_le_exp a ha _)
      apply le_of_mul_le_mul_right _ hp
      refine c.trans ?_
      rw [mul_assoc,← mul_pow,show (2*Fintype.card K:ℝ)*x = a*z by
        unfold a; field_simp,mul_pow]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fact
        (pow_nonneg hz.le _)) hn).trans ?_
      unfold A
      exact le_of_eq (by ring)
    _ = A*(1+z)^Fintype.card (D × Fin m) := by
      rw [← Finset.mul_sum]
      have t := Finset.prod_one_add (f := fun _ : D × Fin m => z) Finset.univ
      simp only [prod_const,card_univ] at t
      rw [t]
      congr 2
    _ ≤ A*(exp z)^Fintype.card (D × Fin m) := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp z
    _ = _ := by
      rw [← exp_natCast_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,exp_add]
      unfold A a
      ring

/-- Uniform comparison with a sublinear logarithmic cost. The functions
may depend on the degree, and can include indicators of prescribed entries. -/
theorem weighted_uniform (D : Type) [Fintype D] [DecidableEq D] {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (R₀ : ℕ) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ F H : Wiring D n → ℝ, (∀ u, 0 ≤ H u) →
        (∀ w, 0 < F w → ∀ R ≥ R₀, ∃ S, Reads (reader R) S w ∧
          ∃ v, Avoid S v w ∧ ∀ u, Agree S w u → Avoid S v u → F w ≤ exp ((1/2)*log n*S.card + C*(log n*n*exp (-c*R)))*H u) →
        ∑ w, F w ≤ (∑ u, H u) * exp (B * (n:ℝ)^(1-δ)) := by
  let d := (1:ℝ)/6
  have hd : 0 < d := by norm_num [d]
  have hb := log_nonneg (alphabet_ge D)
  let α := d/(1+log (alphabet D))
  have ha : 0 < α := by unfold α; positivity
  have hα : α * log (alphabet D) ≤ d := by
    unfold α
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  let δ := min d (α*c/2)
  refine ⟨δ,C*exp c+3*Fintype.card D,lt_min hd (by positivity),by positivity,?_⟩
  filter_upwards [cutoff ha hc (alphabet D) (alphabet_ge D) R₀,eventually_ge_atTop 1]
    with n hR hn F H nn h
  obtain ⟨R,hR,code,tail⟩ := hR
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  let U := C*(log n*n*exp (-c*R))
  let x := (n:ℝ)^((1:ℝ)/2)
  let z := (n:ℝ)^(-d)
  have hz : 0 < z := by unfold z; positivity
  have hx : 0 < x := by unfold x; positivity
  have step : ∑ w, F w / exp U ≤ (∑ u, H u) *
      exp (Fintype.card D * (2*Fintype.card (Code D R) * x / z) + (Fintype.card D:ℝ) * n * z) := by
    apply weighted_bound (reader R) _ _ hx.le hz nn
    intro w hw
    obtain ⟨S,r,v,av,b⟩ := h w (by have := (lt_div_iff₀ (exp_pos U)).mp hw; simpa using this) R hR
    refine ⟨S,r,v,av,fun u hu au => (div_le_iff₀ (exp_pos _)).mpr ((b u hu au).trans ?_)⟩
    rw [show x = exp (log n * (1/2)) by unfold x; rw [rpow_def_of_pos np],
      ← exp_natCast_mul, mul_right_comm _ (H u), ← exp_add]
    unfold U
    exact le_of_eq (by ring_nf)
  have cost : (Fintype.card (Code D R):ℝ)*x/z ≤ (n:ℝ)^(1-d) := by
    have k := code_bound D h1 (code.trans (mul_le_mul_of_nonneg_left hα (log_nonneg h1)))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right k hx.le) hz.le).trans_eq ?_
    unfold x z d
    rw [← rpow_add np,← rpow_sub np]
    norm_num
  have nz : (n:ℝ)*z = (n:ℝ)^(1-d) := by rw [sub_eq_add_neg,rpow_add np,rpow_one]
  rw [← sum_div,div_le_iff₀ (exp_pos U),mul_assoc,← exp_add] at step
  refine step.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (sum_nonneg (fun _ _ => nn _)))
  have l := rpow_le_rpow_of_exponent_le h1
    (show 1-d ≤ 1-δ from sub_le_sub_left (min_le_left ..) _)
  have r := rpow_le_rpow_of_exponent_le h1
    (show 1-α*c/2 ≤ 1-δ from sub_le_sub_left (min_le_right ..) _)
  rw [mul_assoc _ (n:ℝ) z,nz]
  have bd := tail.trans (mul_le_mul_of_nonneg_left r (exp_pos _).le)
  unfold U
  have dd := Nat.cast_nonneg (α := ℝ) (Fintype.card D)
  rw [mul_assoc 2 _ x,mul_div_assoc 2]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cost.trans l) (by norm_num : (0:ℝ) ≤ 2)) dd)
    (mul_le_mul_of_nonneg_left l dd)) (mul_le_mul_of_nonneg_left bd hC)).trans_eq ?_
  ring

end IsingGraphCovers.Hidden
