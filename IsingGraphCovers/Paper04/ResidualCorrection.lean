module
public import IsingGraphCovers.Paper04.LayerRounding

/-! The local residual estimate needed for the first displacement of the median. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

variable {J x : ℝ} {q : ℕ → ℝ}

/-- Only the residual with a macroscopic number of sheets at the interior
phase is tested. Its reference weight is the four isolated triangle types. -/
def InteriorExpansion (J x : ℝ) : Prop :=
  ∀ (u : ℕ → ℝ) (h : ℕ → ℕ),
    Tendsto (fun n => u n-reference J x n) atTop (𝓝 0) →
    Tendsto (fun n => share n (h n)) atTop (𝓝 x) →
    Tendsto (fun n => log (rest J (h n) (u n)) / exp (aTri (tanh J)*u n))
      atTop (𝓝 4)

theorem normalize_triangle_weight (H : Law J) (x u : ℝ) (n : ℕ) :
    exp (aTri (tanh J)*u) / unitScale J n =
    exp (aTri (tanh J)*(u-reference J x n + offset J x)) := by
  rw [unitScale,rpow_def_of_pos (size_pos n),← exp_sub]
  congr 1
  unfold reference power offset
  have := H.count.ha
  field_simp
  ring

theorem InteriorExpansion.scaled (F : InteriorExpansion J x) (H : Endpoint J)
    (j : Jump J x) (hq : Exact J q) {h : ℕ → ℕ}
    (hh : Tendsto (fun n => share n (h n)) atTop (𝓝 x)) :
    Tendsto (fun n => log (rest J (h n) (q n))/unitScale J n) atTop (𝓝 (lead J x)) ∧
    ∀ᶠ n in atTop, 0 < rest J (h n) (q n) := by
  have e := H.location j hq
  have a := F q h e hh
  have b := ((e.add_const (offset J x)).const_mul (aTri (tanh J))).rexp
  rw [zero_add] at b
  constructor
  · refine (a.mul b).congr fun n => ?_
    rw [← normalize_triangle_weight H.toLaw,← mul_div_assoc,div_mul_cancel₀ _ (exp_pos _).ne']
  filter_upwards [a.eventually_const_lt (show (0:ℝ) < 4 by norm_num)] with n hn
  rw [lt_div_iff₀ (exp_pos _),zero_mul] at hn
  have lo : 0 ≤ rest J (h n) (q n) := by
    unfold rest Graph.residualMoment Residual.mean
    apply div_nonneg _ (Residual.denom_pos ..).le
    refine Finset.sum_nonneg fun w _ => ?_
    split <;> positivity
  exact lt_of_le_of_ne lo fun e => hn.ne (by rw [← e,log_zero])

def displacement (J x : ℝ) (q : ℕ → ℝ) (n : ℕ) :=
  size n * (q n-reference J x n)/unitScale J n

def coefficient (J x : ℝ) := lead J x/(gain J*(1-x))

theorem layer_balance {n h : ℕ} (H : Law J) (j : Jump J x) (hq : Exact J q)
    (hn : 1 ≤ n) (hh : h ≤ n+1) (hr : 0 < rest J h (q n)) :
    |log (layerMass J n (q n) h) + log 2 + size n * barrier x (share n h) +
      unitScale J n * (displacement J x q n * (gain J*(1-share n h))) -
      log (rest J h (q n))| ≤ overhead n := by
  have p := scale_pos J n
  rw [log_layer H hq hn hh hr,displacement,← mul_assoc (unitScale J n),mul_div_cancel₀ _ p.ne']
  have e : size n * (1-share n h) = (h:ℝ) := by
    rw [share,sub_sub_cancel,mul_div_cancel₀ _ (size_pos n).ne']
  convert entropy H j hh using 2
  linear_combination gain J * (q n-reference J x n) * e

theorem gap_convergence (H : Law J) (j : Jump J x) {h : ℕ → ℕ}
    (hh : Tendsto (fun n => share n (h n)) atTop (𝓝 x)) :
    Tendsto (fun n => gain J*(1-share n (h n))) atTop (𝓝 (gain J*(1-x))) ∧
    ∀ᶠ n in atTop, 0 < gain J*(1-share n (h n)) := by
  have a := (hh.const_sub 1).const_mul (gain J)
  exact ⟨a,a.eventually_const_lt (jump_size H j)⟩

end IsingGraphCovers.Tetrahedron
