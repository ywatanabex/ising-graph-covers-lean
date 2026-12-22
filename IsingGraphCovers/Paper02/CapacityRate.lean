module
public import IsingGraphCovers.Paper02.FrameBound
public import IsingGraphCovers.Paper01.CapacityRank

/-! At speed m log m, a fixed coding radius costs only O(m).
The radius can therefore tend to infinity after the sheet number. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set Residual
open scoped Topology Classical
variable {V E : Type} {G : Graph V E} {m R : ℕ} {w : Wiring E m}

private theorem propagate {S : Inputs E m} {x y : V × Fin m} (p : Route G w S R x y)
    (P : V × Fin m → Prop) (hp : ∀ a : E × Fin m, a ∉ S →
      (P (G.src a.1,a.2) ↔ P (G.dst a.1,w a.1 a.2))) : P x ↔ P y := by
  induction p with
  | stay => rfl
  | fwd h _ ih => exact (hp _ h).trans ih
  | bwd h _ ih => exact (hp _ h).symm.trans ih

variable [Fintype E] [DecidableEq E]

theorem connected_capacity [Fintype V] [DecidableEq V]
    (h : (G.lift w).support.Connected) (R : ℕ) :
    capacity G w R + Fintype.card V * m ≤ Fintype.card E * m + 1 := by
  obtain ⟨S,s,eq⟩ := attained G w R
  obtain ⟨x⟩ := h.nonempty
  let f : Spin (V × Fin m) → Bool × Spin ↥(Sᶜ) :=
    fun u => (u x, fun a => u (G.src a.val.1,a.val.2) ^^ u (G.dst a.val.1,w a.val.1 a.val.2))
  have inj : Function.Injective f := by
    intro u v he
    let P := fun z => u z = v z
    have hp (a : E × Fin m) (ha : a ∉ S) :
        P (G.src a.1,a.2) ↔ P (G.dst a.1,w a.1 a.2) := by
      have e := congrFun (congrArg Prod.snd he) (⟨a,Finset.mem_compl.mpr ha⟩ : ↥(Sᶜ))
      exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a = c ↔ b = d) by decide) _ _ _ _ e
    have step (a : E × Fin m) : P ((G.lift w).src a) ↔ P ((G.lift w).dst a) := by
      by_cases ha : a ∈ S
      · exact propagate (s a ha) P hp
      exact hp a ha
    have reach {z y : V × Fin m} (p : (G.lift w).support.Walk z y) : P z ↔ P y := by
      induction p with
      | nil => rfl
      | cons edge _ ih =>
        apply Iff.trans _ ih
        obtain ⟨a,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := edge
        · exact step a
        exact (step a).symm
    funext y
    exact (reach (h.preconnected x y).some).mp (congrArg Prod.fst he)
  have H := Fintype.card_le_of_injective f inj
  simp only [Spin,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe,Finset.card_compl] at H
  rw [← pow_succ'] at H
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp H
  have hs := S.card_le_univ
  rw [Fintype.card_prod,Fintype.card_fin] at hs
  omega

def codeCost (E : Type) [Fintype E] (R : ℕ) : ℝ :=
  Fintype.card E * ((Fintype.card (Code E R) : ℝ)+1)

theorem capacity_mean (G : Graph V E) (R : ℕ) (hm : 0 < (m:ℝ)) :
    mean Finset.univ (fun w : Wiring E m => exp (log m * capacity G w R)) ≤
      exp (m * codeCost E R) := by
  have H := exponential_bound (reader R)
    (fun w : Wiring E m => exp (log m * capacity G w R)) hm.le one_pos
    (fun w _ => by
      obtain ⟨S,h,e⟩ := attained G w R
      exact ⟨S,h.reads,by rw [e,mul_comm,exp_natCast_mul,exp_log hm]⟩)
  rw [mean,div_le_iff₀ (denom_pos ..),mul_comm]
  apply H.trans
  rw [Wiring.count,Nat.cast_pow]
  exact le_of_eq (by unfold denom codeCost; ring_nf)

theorem exp_bound {F : Wiring E m → ℝ} (hm : 0 < (m:ℝ)) (U : ℝ)
    (h : ∀ w, F w ≤ exp (log m * capacity G w R + U)) :
    mean Finset.univ F ≤ exp (m * codeCost E R + U) := by
  rw [exp_add]
  refine (mean_mono _ (g := fun w => exp (log m * capacity G w R + U)) (fun w _ => h w)).trans ?_
  simp only [mean,exp_add,← Finset.sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (capacity_mean G R hm) (exp_pos _).le

/-- Upper bound matching the count for k closed cycles. The last hidden
input in the bound k m + 1 is needed for connected covers. -/
theorem upper_rate {a k t c C : ℝ} (hc : 0 < c)
    {G : Graph V E} {F : ∀ n, Wiring E n → ℝ} {r : ℕ → ℝ} {R₀ : ℕ}
    (pos : ∀ n, 1 < n → 0 < mean Finset.univ (F n))
    (eq : ∀ n, 1 < n → r n = log (mean Finset.univ (F n)) / (n * log n))
    (bd : ∀ n, 1 < n → ∀ w, 0 < F n w → ∀ R ≥ R₀,
      (capacity G w R : ℝ) ≤ k*n+1 ∧
      F n w ≤ exp (t*log n*(a * capacity G w R + C*n*exp (-c*R)))) :
    ∀ b > k * max 0 (t*a-1), ∀ᶠ n in atTop, r n < b := by
  let d := max 0 (t*a-1)
  intro b hb
  have lim : Tendsto (fun R : ℕ => exp (-c*R)) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    simp only [neg_mul]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨R,hR,hb'⟩ := ((eventually_ge_atTop R₀).and
    (((lim.const_mul (t*C)).const_add (k*d)).eventually_lt_const
      (show k*d + t*C*0 < b by simpa using hb))).exists
  let z := k*d + t*C*exp (-c*R)
  have toward : Tendsto (fun n : ℕ => (codeCost E R / log n + d/n) + z) atTop (𝓝 z) := by
    have N := tendsto_natCast_atTop_atTop (R := ℝ)
    simpa using ((tendsto_const_nhds (x := codeCost E R) |>.div_atTop
      (tendsto_log_atTop.comp N)).add (tendsto_const_nhds (x := d) |>.div_atTop N)).add_const z
  filter_upwards [eventually_gt_atTop 1,toward.eventually_lt_const hb'] with n hn hn'
  have h1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have lp := log_pos h1
  have du : 0 ≤ d := le_max_left ..
  let U := d*(k*n+1)*log n + t*log n*(C*n*exp (-c*R))
  have u : mean Finset.univ (F n) ≤ exp (n * codeCost E R + U) := by
    apply exp_bound (G := G) np
    intro w
    by_cases h : 0 < F n w
    · obtain ⟨hk,hw⟩ := bd n hn w h R hR
      apply hw.trans
      apply exp_le_exp.mpr
      have hcap := (mul_le_mul_of_nonneg_right (show t*a-1 ≤ d from le_max_right ..)
        (Nat.cast_nonneg (α := ℝ) (capacity G w R))).trans (mul_le_mul_of_nonneg_left hk du)
      unfold U
      linarith [mul_le_mul_of_nonneg_right hcap lp.le]
    exact (le_of_not_gt h).trans (exp_pos _).le
  rw [eq n hn]
  refine lt_of_le_of_lt ((div_le_div_of_nonneg_right
    ((log_le_iff_le_exp (pos n hn)).mpr u) (mul_pos np lp).le).trans (le_of_eq ?_)) hn'
  unfold U z
  field_simp
  ring

end IsingGraphCovers.Hidden
