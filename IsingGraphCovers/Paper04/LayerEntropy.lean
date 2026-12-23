module
public import IsingGraphCovers.Paper04.InteriorLayer

/-! Uniform entropy cost relative to the all-tetrahedral layer. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter
open scoped Classical Topology

open Residual
variable {J x : ℝ} {n h : ℕ} {q : ℕ → ℝ}

def factorCount (n h : ℕ) := ((n+1).choose h:ℝ) * denom 3 h

theorem share_mem (hh : h ≤ n+1) : share n h ∈ Set.Icc (0:ℝ) 1 := by
  have a : (h:ℝ) ≤ size n := by unfold size; exact_mod_cast hh
  exact ⟨sub_nonneg.mpr ((div_le_one (size_pos n)).mpr a),
    sub_le_self _ (div_nonneg (by positivity) (size_pos n).le)⟩

theorem factor_pos (hh : h ≤ n+1) : 0 < factorCount n h :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hh)) (denom_pos ..)

theorem factor_log (hh : h ≤ n+1) :
    log (factorCount n h) = log (Residual.weight 3 (n+1) (n+1-h)) -
      log (Residual.weight 3 (n+1) (n+1)) := by
  have e : Residual.weight 3 (n+1) (n+1-h) =
      factorCount n h * Residual.weight 3 (n+1) (n+1) := by
    rw [Residual.weight,Residual.weight,Nat.choose_symm hh,Nat.sub_sub_self hh,
      Nat.choose_self,Nat.sub_self,show denom 3 0 = 1 by norm_num [denom],factorCount]
    ring
  rw [e,log_mul (factor_pos hh).ne' (weight_pos _ le_rfl).ne',add_sub_cancel_right]

def overhead (n : ℕ) := 10*(1+log (size n))

theorem entropy (H : Law J) (jump : Jump J x) (hh : h ≤ n+1) :
    |log (factorCount n h) - reference J x n * (gain J*h) +
      size n * barrier x (share n h)| ≤ overhead n := by
  have l := weight_error 3 n (n+1-h) (Nat.sub_le ..)
  have u := weight_error 3 n (n+1) le_rfl
  have a := size_pos n
  have e : ((n+1-h : ℕ):ℝ)/size n = share n h := by
    rw [Nat.cast_sub hh,show (↑(n+1):ℝ) = size n from rfl,sub_div,div_self a.ne',share]
  rw [e] at l
  rw [show (↑(n+1):ℝ) = size n from rfl,div_self a.ne'] at u
  norm_num at l u
  have f : reference J x n * gain J = 3*log (size n)+ Count.critical 3 x := by
    have hx : 0 < 1-x := by linarith [jump.small.2]
    rw [reference,Count.critical,log_mul jump.small.1.ne' (pow_pos hx 2).ne',log_pow]
    have := H.count.ha
    push_cast
    field_simp
    ring
  have g : size n * (1-share n h) = (h:ℝ) := by
    rw [share,sub_sub_cancel,mul_div_cancel₀ _ a.ne']
  have r (z : ℝ) : Rate.rate 3 (Count.critical 3 x) z =
      baseScore 3 n z + (3*log (size n)+Count.critical 3 x)*z := by
    unfold baseScore Rate.rate
    ring
  rw [factor_log hh,barrier,r,r,← mul_assoc,f,← g,overhead]
  rw [abs_le] at l u ⊢
  constructor <;> linarith

theorem log_layer (H : Law J) (hq : Exact J q) (hn : 1 ≤ n) (hh : h ≤ n+1)
    (hr : 0 < rest J h (q n)) :
    log (layerMass J n (q n) h) = -log 2 + log (factorCount n h) -
      q n * (gain J*h) + log (rest J h (q n)) := by
  rw [layerMass,H.layer_formula _ hh,← H.mass_eq,hq n hn]
  change log (1/2 * (factorCount n h * _)) = _
  have p := factor_pos hh
  rw [log_mul (by norm_num) (by positivity),log_mul p.ne' (by positivity),
    log_mul (exp_pos _).ne' hr.ne',log_exp,one_div,log_inv]
  ring

end IsingGraphCovers.Tetrahedron
