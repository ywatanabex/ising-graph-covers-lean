module
public import IsingGraphCovers.Paper03.RankOne
public import IsingGraphCovers.Paper03.CubicCount

/-! Logarithmic exponents of exact encodings. The equivalences apply along
any subsequence, including when the source exponent does not converge. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Coding
open Filter Topology Real Cycles
open scoped Classical
variable {d : ℕ} {l : ℕ → ℕ}

theorem speed_pos : ∀ᶠ m in atTop, 0 < speed m := by
  filter_upwards [negligible zero_lt_one 1,eventually_gt_atTop 0] with m h hm
  linarith [show (0:ℝ) < m by positivity]

theorem linear {f : ℕ → ℝ} (C : ℝ) (hf : ∀ᶠ m in atTop, |f m| ≤ C*m) :
    Tendsto (fun m => f m / speed m) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [negligible (half_pos he) C,hf,speed_pos] with m h b p
  rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_pos p,div_lt_iff₀ p]
  exact lt_of_le_of_lt (b.trans h) (mul_lt_mul_of_pos_right (by linarith) p)

theorem coarse (hd : 0 < d) (hl : ∀ m, l m ≤ d) {m : ℕ} (hm : 0 < m) :
    m ≤ d*m+l m ∧ (↑(d*m+l m):ℝ) ≤ 2*d*m := by
  have b := Nat.le_mul_of_pos_right d hm
  constructor
  · exact (Nat.le_mul_of_pos_left m hd).trans (Nat.le_add_right ..)
  · have h : d*m+l m ≤ 2*d*m := by have := hl m; nlinarith
    exact_mod_cast h

theorem ratio (hd : 0 < d) (hl : ∀ m, l m ≤ d) :
    Tendsto (fun m => speed (d*m+l m) / speed m) atTop (𝓝 (d:ℝ)) := by
  have r : Tendsto (fun m => (speed (d*m+l m) - d*speed m) / speed m) atTop (𝓝 0) := by
    apply linear (4*d + 2*d*log (2*d))
    filter_upwards [eventually_gt_atTop 0] with m hm
    let n := d*m+l m
    obtain ⟨lo,hi⟩ := coarse hd hl hm
    have pn : 0 < n := lt_of_lt_of_le hm lo
    have h1 := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hm) (Nat.cast_le.mpr lo)
    have h2 := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr pn) hi
    rw [log_mul (by positivity) (by positivity)] at h2
    have t : 0 ≤ log (2*d) := log_nonneg (by
      have : 1 ≤ (d:ℝ) := by exact_mod_cast hd
      linarith)
    have e : (n:ℝ) = d*(m:ℝ)+l m := by simp [n]
    change |speed n - d*speed m| ≤ _
    unfold speed
    rw [abs_le]
    have a := Residual.factorial_gap n
    have b := Residual.factorial_gap m
    have dl : (l m:ℝ)*log m ≤ (d:ℝ)*m :=
      mul_le_mul (Nat.cast_le.mpr (hl m))
        (by linarith [log_le_sub_one_of_pos (show 0 < (m:ℝ) by positivity)])
        (log_natCast_nonneg m) (by positivity)
    have g := mul_nonneg (Nat.cast_nonneg (α := ℝ) (l m)) (log_natCast_nonneg m)
    have q := congrArg (fun x : ℝ => x*log m) e
    constructor
    · linarith [a.1,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α := ℝ) d),
        mul_nonneg (show (0:ℝ) ≤ 2*d*m by positivity) t,show (n:ℝ) ≤ 2*d*m from hi]
    · linarith [a.2,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left b.1 (Nat.cast_nonneg (α := ℝ) d),
        mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*d*m from hi) t]
  have u := r.add_const (d:ℝ)
  rw [zero_add] at u
  apply u.congr'
  filter_upwards [speed_pos] with m hm
  field_simp
  ring

theorem transfer (hd : 0 < d) (hl : ∀ m, l m ≤ d) {a b : ℕ → ℝ} (C : ℝ)
    (gap : ∀ᶠ m in atTop, |b m - speed (d*m+l m) - (a m - speed m)| ≤ C*m)
    {F : Filter ℕ} (hf : F ≤ atTop) (h : ℝ) :
    Tendsto (fun m => a m / speed m) F (𝓝 h) ↔
    Tendsto (fun m => b m / speed (d*m+l m)) F (𝓝 (1+(h-1)/d)) := by
  have q := (ratio hd hl).mono_left hf
  have e := (linear C gap).mono_left hf
  have p : (d:ℝ) ≠ 0 := by positivity
  have ok : ∀ᶠ m in F, 0 < speed m ∧ 0 < speed (d*m+l m) := by
    have hn : Tendsto (fun m => d*m+l m) atTop atTop :=
      tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m hd).trans (Nat.le_add_right ..)) tendsto_id
    exact (speed_pos.and (hn.eventually speed_pos)).filter_mono hf
  constructor
  · intro t
    have z := (((t.sub_const 1).add e).div q p).const_add 1
    rw [add_zero] at z
    apply z.congr'
    filter_upwards [ok] with m hm
    simp only [Pi.div_apply]
    obtain ⟨s,t⟩ := hm
    field_simp
    ring
  intro t
  have z := ((((t.sub_const 1).mul q).sub e).add_const 1)
  rw [show (1+(h-1)/(d:ℝ)-1)*d-0+1 = h by field_simp;ring] at z
  apply z.congr'
  filter_upwards [ok] with m hm
  obtain ⟨s,t⟩ := hm
  field_simp
  ring

variable {F : Filter ℕ} (hf : F ≤ atTop) (h : ℝ)
include hf

theorem pair {r : ℕ} (hr : 0 < r) (S : ∀ m, Finset (Wiring (Fin r) m))
    (cls : ∀ m σ w, w ∈ S m → PairCode.conjugate σ w ∈ S m)
    (pos : ∀ᶠ m in atTop, (S m).Nonempty) :
    Tendsto (fun m => log (S m).card / speed m) F (𝓝 h) ↔
    Tendsto (fun m => log (Frames.output PairCode.encode (S m)).card / speed ((r+2)*m))
      F (𝓝 (1+(h-1)/((r:ℝ)+2))) := by
  have hd : 0 < r+2 := by omega
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_add]
  apply transfer (l := fun _ => 0) hd (by simp) 0 _ hf
  filter_upwards [pos] with m hm
  have e := PairCode.exact_pairs hr (S m) (cls m)
  have p := Finset.card_pos.mpr hm
  have b := Nat.pos_of_mul_pos_right (e.symm ▸
    (show 0 < ((r+2)*m).factorial * (S m).card by positivity) :
    0 < (Frames.output PairCode.encode (S m)).card * m.factorial)
  have t := congrArg (fun k : ℕ => log k) e
  simp only [Nat.cast_mul] at t
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at t
  simp only [abs_le,Nat.add_zero]
  unfold speed
  constructor <;> linarith

theorem colours {r k : ℕ} (hl : ∀ m, l m ≤ 3) (S : ∀ m, Finset (Colour.Input r m k))
    (cls : ∀ m σ w, w ∈ S m → Colour.rename σ w ∈ S m)
    (pos : ∀ᶠ m in atTop, (S m).Nonempty) :
    Tendsto (fun m => log (S m).card / speed m) F (𝓝 h) ↔
    Tendsto (fun m => log (((3*m+l m).choose (l m) *
      (Frames.output Colour.encode (S m)).card : ℕ) : ℝ) / speed (3*m+l m))
      F (𝓝 (2/3+h/3)) := by
  rw [show 2/3+h/3 = 1+(h-1)/(↑(3:ℕ):ℝ) by norm_num; ring]
  apply transfer (by decide) hl (speed 3) _ hf
  filter_upwards [pos,eventually_ge_atTop 1] with m hm hm'
  have e := Colour.with_remainder (S m) (cls m) (l m)
  let z := (3*m+l m).choose (l m) * (Frames.output Colour.encode (S m)).card
  have p := Finset.card_pos.mpr hm
  have b : 0 < z := by
    by_contra! hz
    change z * _ * _ = _ at e
    rw [Nat.eq_zero_of_le_zero hz,zero_mul,zero_mul] at e
    exact (show 0 < (3*m+l m).factorial * (S m).card by positivity).ne e
  have t := congrArg (fun k : ℕ => log k) (show z * m.factorial * (l m).factorial =
    (3*m+l m).factorial * (S m).card from e)
  change log (((z * m.factorial * (l m).factorial : ℕ) : ℝ)) = _ at t
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at t
  rw [Nat.cast_mul (3*m+l m).factorial (S m).card,log_mul (by positivity) (by positivity)] at t
  have up : speed (l m) ≤ speed 3 :=
    log_le_log (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (hl m)))
  have le := le_mul_of_one_le_right (speed_nonneg 3)
    (show 1 ≤ (m:ℝ) by exact_mod_cast hm')
  change |log z - _ - _| ≤ _
  rw [abs_le]
  have a := speed_nonneg (l m)
  unfold speed at *
  constructor <;> linarith

theorem cubic (S : ∀ m, Finset (Cubic.Tuple m))
    (cls : ∀ m σ w, w ∈ S m → PairCode.conjugate σ w ∈ S m)
    (pos : ∀ᶠ m in atTop, (S m).Nonempty) :
    Tendsto (fun m => log (S m).card / speed m) F (𝓝 h) ↔
    Tendsto (fun m => log (Frames.output Cubic.plain (S m)).card / speed (104*m))
      F (𝓝 (1+(h-1)/104)) := by
  rw [← Nat.cast_ofNat (R := ℝ) (n := 104)]
  apply transfer (l := fun _ => 0) (by decide) (by simp) (104 * log 104) _ hf
  filter_upwards [pos] with m hm
  obtain ⟨lo,hi⟩ := Cubic.count (S m) (cls m)
  have p := Finset.card_pos.mpr hm
  have b := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (show 0 < (104*m).factorial * (S m).card by positivity) hi))
  have a := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr lo)
  have c := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hi)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at a
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow] at c
  push_cast at c
  simp only [abs_le,Nat.add_zero]
  unfold speed
  constructor <;> linarith [show 0 ≤ 104 * log 104 * (m:ℝ) by positivity]

end IsingGraphCovers.Coding
