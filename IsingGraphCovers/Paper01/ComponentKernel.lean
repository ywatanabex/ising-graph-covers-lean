module
public import IsingGraphCovers.Paper01.Bounds

/-! Part I B. Finite component types, with b = r − 1 and cost b + 1/d.
For the leading term, a zero upper rate on the connected diagonal suffices. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.PhaseDiagram
open Real Filter Set
open scoped Topology Classical

variable {I : Type}

structure Types (I : Type) where
  b : ℝ
  pos : 0 < b
  d : I → ℕ
  degree : ∀ i, 1 ≤ d i
  block : ℕ → Finset I
  mem : ∀ i n, i ∈ block n ↔ d i = n
  one : I
  base : d one = 1
  Δ : I → ℝ
  gain : ∀ i, 0 < Δ i
  cost : I → ℝ
  aut : ∀ i, cost i ≤ log (d i)

namespace Types
variable (T : Types I)

def fee (i : I) := T.b + 1/(T.d i:ℝ)
def line (t : ℝ) (i : I) := t*T.Δ i - T.fee i
def ratio (i : I) := T.fee i/T.Δ i

/-- Coefficient contributed by one connected type, with logAut = cost. -/
def term (t : ℝ) (N : ℕ) (i : I) :=
  exp ((t*T.Δ i-T.b) * T.d i * log N - T.cost i)

def B (t : ℝ) (N d : ℕ) := ∑ i ∈ T.block d, T.term t N i
def Cold (s : ℝ) := ∃ C ≥ (0:ℝ), ∀ d : ℕ, 1 ≤ d → T.B s d d ≤ exp (C*d)

/-- An ε fraction of the leading scale, plus an extensive remainder. -/
def DiagonalBound (s ε : ℝ) := ∃ C ≥ (0:ℝ), ∀ d : ℕ, 1 ≤ d →
  T.B s d d ≤ exp ((ε * log d + C)*d)

def ZeroRate (s : ℝ) := ∀ ε > (0:ℝ), T.DiagonalBound s ε

theorem Cold.zeroRate {T : Types I} {s : ℝ} (h : T.Cold s) : T.ZeroRate s := by
  obtain ⟨C,hC,b⟩ := h
  refine fun ε he => ⟨C,hC,fun d hd => (b d hd).trans (exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg he.le
    (log_nonneg (by exact_mod_cast hd)))) (by positivity)

theorem dp (i : I) : 0 < (T.d i : ℝ) := by exact_mod_cast T.degree i

theorem individual (t : ℝ) (N : ℕ) (i : I) :
    T.term t N i ≤ T.B t N (T.d i) :=
  Finset.single_le_sum (f := T.term t N) (fun _ _ => (exp_pos _).le)
    ((T.mem i _).mpr rfl)

theorem slope {s : ℝ} (h : T.ZeroRate s) {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℕ, ∀ i, D < T.d i → s*T.Δ i ≤ T.b+δ := by
  obtain ⟨C,_,hc⟩ := h _ (half_pos hd)
  obtain ⟨D,hD⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop ((C+1)/(δ/2))))
  refine ⟨D,fun i hi => ?_⟩
  have a := exp_le_exp.mp ((T.individual s (T.d i) i).trans (hc _ (T.degree i)))
  have l : (C+1)/(δ/2) < log (T.d i) := hD _ hi.le
  rw [div_lt_iff₀ (half_pos hd)] at l
  have p := T.dp i
  have b := (T.aut i).trans (log_le_sub_one_of_pos p)
  have lg : 0 ≤ log (T.d i) := log_nonneg (by exact_mod_cast T.degree i)
  by_contra! hn
  linarith [mul_lt_mul_of_pos_left l p,
    mul_le_mul_of_nonneg_right hn.le (mul_nonneg p.le lg)]

theorem tail {s t : ℝ} (h : T.ZeroRate s) (ht : 0 ≤ t) (hs : t < s) :
    ∃ D : ℕ, ∃ κ > (0:ℝ), ∀ u ∈ Icc (0:ℝ) t, ∀ i, D < T.d i → T.line u i ≤ -κ := by
  have sp := ht.trans_lt hs
  have hb := T.pos
  let κ := (s-t)*T.b/(2*s)
  have hk : 0 < κ := by unfold κ; exact div_pos (mul_pos (sub_pos.mpr hs) hb) (by positivity)
  obtain ⟨D,hD⟩ := T.slope h hk
  refine ⟨D,κ,hk,fun u hu i hi => ?_⟩
  have gap : 2*s*κ = (s-t)*T.b := by unfold κ; field_simp
  have key : t*T.Δ i ≤ T.b-κ := by
    apply le_of_mul_le_mul_left _ sp
    linarith [mul_le_mul_of_nonneg_left (hD i hi) ht,mul_nonneg (sub_nonneg.mpr hs.le) hk.le]
  unfold line fee
  linarith [mul_le_mul_of_nonneg_right hu.2 (T.gain i).le,one_div_pos.mpr (T.dp i)]

/-- Point a sheet in a multiset of components, then remove its component.
For total parameter N, Z(t,N,m) has normalization (m!)^b N^(-bm). -/
structure Partition (T : Types I) where
  Z : ℝ → ℕ → ℕ → ℝ
  zero : ∀ t N, Z t N 0 = 1
  pos : ∀ t N m, 0 < Z t N m
  point : ∀ t N (m : ℕ), 1 ≤ m → m * Z t N m =
    ∑ j ∈ Finset.range m, ((m-j:ℕ):ℝ) * T.B t N (m-j) * Z t N j
  floor : ∀ t ≥ (0:ℝ), ∀ (N : ℕ), exp (-T.b*N) ≤ Z t N N

end Types
end IsingGraphCovers.PhaseDiagram
