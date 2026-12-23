module
public import IsingGraphCovers.Paper04.Colours

/-! Uniform logarithmic estimate for the exact factorial prescription weight. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset
def fac (k : ℕ) := log (k.factorial:ℝ)

private theorem scaled {n k : ℕ} (hk : k ≤ n+1) :
    |fac k - ((k:ℝ)*(log (size n)-1) + size n*L (k/size n))| ≤ 1+log (size n) := by
  have t := Residual.weight_error 1 n k hk
  have hw : Residual.weight 1 (n+1) k = (k.factorial:ℝ)⁻¹ := by
    have e : ((n+1).choose k:ℝ)*k.factorial*↑(n+1-k).factorial = ↑(n+1).factorial :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
    have a : (k.factorial:ℝ) ≠ 0 := by positivity
    have b : (↑(n+1).factorial:ℝ) ≠ 0 := by positivity
    simp only [Residual.weight,Residual.denom,pow_one]
    field_simp
    linarith
  rw [hw,log_inv,baseScore,Rate.rate] at t
  norm_num at t
  have e : size n * (k / size n) = (k:ℝ) := mul_div_cancel₀ _ (size_pos n).ne'
  rw [← abs_neg]
  unfold L fac
  convert t using 2
  linear_combination (1-log (size n))*e

def count (d : E → ℕ) := ∑ i, d i
def total (n : ℕ) (d : E → ℕ) := (count d:ℝ) / size n
def fractions (n : ℕ) (d : E → ℕ) (i : E) := (d i:ℝ) / size n

theorem sum_frac (n : ℕ) (d : E → ℕ) : ∑ i, fractions n d i = total n d := by
  simp [fractions,total,count,← Finset.sum_div]

theorem total_mem {n : ℕ} {d : E → ℕ} (h : count d ≤ n+1) :
    total n d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by positivity) (size_pos n).le,(div_le_one (size_pos n)).mpr (by
    unfold size; exact_mod_cast h)⟩

/-- Log of the expected number of prescribed disjoint diamonds, with no
restriction on the remaining pairs. The tilt rewards the prescribed copies. -/
def ticket (n : ℕ) (c : ℝ) (d : E → ℕ) :=
  let h := n+1-count d
  (2*log (size n)+c)*count d - 2*fac (n+1) - 4*fac h +
    ∑ i, (fac (h+d i) - fac (d i))

private theorem colour_error {n : ℕ} {d : E → ℕ} (hd : count d ≤ n+1) :
    let h := n+1-count d
    |(∑ i, (fac (h+d i) - fac (d i))) -
      (6*h*(log (size n)-1) + size n * ∑ i, (L (1-total n d+fractions n d i) -
        L (fractions n d i)))| ≤ 12*(1+log (size n)) := by
  intro h
  have hm := size_pos n
  have fr : (h:ℝ)/size n = 1-total n d := by
    rw [show (h:ℝ) = size n - count d from Nat.cast_sub hd,sub_div,div_self hm.ne',total]
  have b (i : E) :
      |(fac (h+d i)-fac (d i)) - ((h:ℝ)*(log (size n)-1) +
        size n*(L (1-total n d+fractions n d i)-L (fractions n d i)))| ≤
      2*(1+log (size n)) := by
    have le : d i ≤ count d := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have a := scaled (n := n) (k := h+d i) (by unfold h; omega)
    rw [Nat.cast_add,add_div,fr] at a
    unfold fractions
    rw [abs_le] at *
    constructor <;> linarith [abs_le.mp (scaled (le.trans hd))]
  have s := (abs_sum_le_sum_abs _ (univ : Finset E)).trans (sum_le_sum (fun i _ => b i))
  rw [sum_sub_distrib,sum_add_distrib,sum_const,← mul_sum,sum_const,card_univ,
    show Fintype.card E = 6 from Fintype.card_fin _] at s
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at s
  convert s using 1 <;> ring_nf

theorem ticket_error {n : ℕ} {d : E → ℕ} (hd : count d ≤ n+1) (c : ℝ) :
    |ticket n c d - size n * colourScore c (total n d) (fractions n d)| ≤
      18*(1+log (size n)) := by
  have hm := size_pos n
  have fr : ((n+1-count d:ℕ):ℝ)/size n = 1-total n d := by
    rw [Nat.cast_sub hd,show (↑(n+1):ℝ) = size n from rfl,sub_div,div_self hm.ne',total]
  have a := scaled (n := n) (Nat.sub_le (n+1) (count d))
  have b := scaled (n := n) (le_refl (n+1))
  have s := colour_error hd
  dsimp only at s
  rw [fr,Nat.cast_sub hd] at a
  rw [Nat.cast_sub hd] at s
  rw [show (↑(n+1):ℝ) = size n from rfl,div_self hm.ne',show L 1 = 0 by simp [L]] at b
  have t : size n * total n d = count d := mul_div_cancel₀ _ hm.ne'
  rw [show (↑(n+1):ℝ) = size n from rfl] at a s
  unfold ticket colourScore
  dsimp only
  rw [abs_le] at a b s ⊢
  have t' := congrArg (fun z => (2+c)*z) t
  constructor <;> linarith

end IsingGraphCovers.Tetrahedron.Diamond
