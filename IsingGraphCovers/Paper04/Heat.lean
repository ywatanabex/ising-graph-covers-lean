module
public import IsingGraphCovers.Paper04.Slow

/-! Single-site heat bath as a finite stochastic kernel. A contraction on
one-spin differences gives a total variation bound for every event. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Heat
open Real Finset Chain
open scoped Classical

variable {V : Type} [DecidableEq V]

def put (s : Spin V) (v : V) (b : Bool) : Spin V := Function.update s v b
def Same (v : V) (s u : Spin V) := ∀ i, i ≠ v → s i = u i

theorem same_put (s : Spin V) (v : V) (b : Bool) : Same v s (put s v b) :=
  fun _ h => (Function.update_of_ne h ..).symm

theorem put_eq {v : V} {s u : Spin V} (h : Same v s u) (b : Bool) :
    put s v b = put u v b := by
  funext i
  by_cases hi : i = v
  · simp [put,hi]
  simp [put,hi,h i hi]

variable (W : Spin V → ℝ)
def total (v : V) (s : Spin V) := W (put s v true) + W (put s v false)
def prob (v : V) (s : Spin V) := W (put s v true) / total W v s
def site (v : V) (s u : Spin V) := if Same v s u then W u / total W v s else 0

theorem rev (v : V) (s u : Spin V) : W s * site W v s u = W u * site W v u s := by
  have sym : Same v s u ↔ Same v u s :=
    ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩
  by_cases h : Same v s u
  · rw [site,site,ite_eq_left h,ite_eq_left (sym.mp h),total,put_eq h,put_eq h,total]
    ring
  simp [site,h,← sym]

variable [Fintype V]
def N (V : Type) [Fintype V] : ℝ := Fintype.card V
def kernel (s u : Spin V) := (∑ v, site W v s u) / N V
def action (K : Spin V → Spin V → ℝ) (f : Spin V → ℝ) (s : Spin V) := ∑ u, K s u * f u
def blend (p a b : ℝ) := p*a+(1-p)*b
def sample (v : V) (f : Spin V → ℝ) (s : Spin V) :=
  blend (prob W v s) (f (put s v true)) (f (put s v false))

variable {W}
omit [Fintype V] in
theorem total_pos (pos : ∀ s, 0 < W s) (v : V) (s : Spin V) :
    0 < total W v s := add_pos (pos _) (pos _)

omit [Fintype V] in
theorem prob_mem (pos : ∀ s, 0 < W s) (v : V) (s : Spin V) :
    prob W v s ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(div_pos (pos _) (total_pos pos v s)).le,
    div_le_one_of_le₀ (le_add_of_nonneg_right (pos _).le) (total_pos pos v s).le⟩

theorem apply_site (pos : ∀ s, 0 < W s) (v : V) (s : Spin V) (f : Spin V → ℝ) :
    ∑ u, site W v s u * f u = sample W v f s := by
  have ne : put s v true ≠ put s v false := fun e => by
    simpa [put] using congrFun e v
  let A : Finset (Spin V) := {put s v true,put s v false}
  rw [← sum_subset (subset_univ A) (by
    intro u _ no
    have h : ¬ Same v s u := fun h => by
      apply no
      have e : put s v (u v) = u := by rw [put_eq h]; simp [put]
      cases hu : u v <;> rw [hu] at e <;> simp [A,e]
    simp [site,h])]
  unfold A
  rw [sum_pair ne,site,site,ite_eq_left (same_put _ _ _),ite_eq_left (same_put _ _ _)]
  unfold sample blend prob
  have h : 1 - W (put s v true) / total W v s = W (put s v false) / total W v s := by
    rw [sub_eq_iff_eq_add,← add_div,add_comm,← show total W v s = W (put s v true) + W (put s v false) from rfl,
      div_self (total_pos pos v s).ne']
  rw [h]

theorem apply_kernel (pos : ∀ s, 0 < W s) (f : Spin V → ℝ) (s : Spin V) :
    action (kernel W) f s = (∑ v, sample W v f s) / N V := by
  simp only [action,kernel,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp_rw [apply_site pos]

variable [Nonempty V]
omit [DecidableEq V] in
theorem N_pos : 0 < N V := by unfold N; positivity

theorem stochastic (pos : ∀ s, 0 < W s) : Stochastic (kernel W) := by
  constructor
  · intro s u
    refine div_nonneg (sum_nonneg fun v _ => ?_) N_pos.le
    unfold site
    split
    · exact (div_pos (pos _) (total_pos pos _ _)).le
    exact le_rfl
  intro s
  have h := apply_kernel pos (fun _ => 1) s
  have a (v) : sample W v (fun _ => 1) s = 1 := by unfold sample blend; ring
  simp only [action,mul_one,a,sum_const,card_univ,nsmul_eq_mul] at h
  exact h.trans (div_self N_pos.ne')

omit [Nonempty V] in
theorem reversible (W : Spin V → ℝ) : Reversible (kernel W) W := by
  intro s u
  simp only [kernel,← mul_div_assoc,mul_sum,rev W _ s u]

def Lip (L : ℝ) (f : Spin V → ℝ) :=
  ∀ v s u, Same v s u → |f s - f u| ≤ L

omit [Nonempty V] [Fintype V] in
theorem oscillation {L : ℝ} {f : Spin V → ℝ} (hf : Lip L f) (s u : Spin V)
    (S : Finset V) (eq : ∀ v, v ∉ S → s v = u v) :
    |f s - f u| ≤ S.card * L := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    have := funext fun v => eq v (by simp)
    simp [this]
  | @insert v S hv ih =>
    have e (i) (hi : i ∉ S) : put s v (u v) i = u i := by
      by_cases ne : i = v
      · simp [ne,put]
      rw [← same_put _ _ _ i ne]
      exact eq i (by simp [hi,ne])
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le ..).trans (add_le_add (hf _ _ _ (same_put _ _ _)) (ih _ e))

omit [Nonempty V] [Fintype V] in
theorem blend_diff {p q a b c d L : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hac : |a-c| ≤ L) (hbd : |b-d| ≤ L) (hcd : |c-d| ≤ L) :
    |blend p a b - blend q c d| ≤ L + |p-q| * L := by
  rw [show blend p a b - blend q c d = p*(a-c)+(1-p)*(b-d)+(p-q)*(c-d) by
    unfold blend; ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans ?_) ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hp.2)]
    nlinarith [hp.1,hp.2]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hcd (abs_nonneg _)

def Influence (W : Spin V → ℝ) (a : ℝ) :=
  ∀ i s u, Same i s u → ∑ v, |prob W v s - prob W v u| ≤ a

theorem contracts (pos : ∀ s, 0 < W s) {a L : ℝ} (inf : Influence W a)
    {f : Spin V → ℝ} (hf : Lip L f) (hL : 0 ≤ L) :
    Lip ((1-(1-a)/N V)*L) (action (kernel W) f) := by
  intro i s u h
  have one (v) : |sample W v f s - sample W v f u| ≤
      (if v = i then 0 else L) + |prob W v s - prob W v u| * L := by
    by_cases e : v = i
    · subst v
      simp only [sample,put_eq h,prob,total,sub_self,abs_zero,ite_true,zero_mul,add_zero]
      exact le_rfl
    rw [ite_eq_right e]
    have upd (b) : Same i (put s v b) (put u v b) := by
      intro j hj
      by_cases he : j = v
      · simp [put,he]
      simp [put,he,h j hj]
    exact blend_diff (prob_mem pos v s) (hf _ _ _ (upd true)) (hf _ _ _ (upd false))
      (hf v _ _ (fun j hj => by simp [put,hj]))
  rw [apply_kernel pos,apply_kernel pos,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos N_pos,
    div_le_iff₀ N_pos]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun v _ => one v)).trans ?_)
  rw [sum_add_distrib,← sum_mul]
  have hh : (∑ v : V, if v = i then 0 else L) = N V * L - L := by
    simp_rw [show ∀ v, (if v = i then 0 else L) = L - (if v = i then L else 0) from
      fun v => by split <;> ring]
    simp [sum_sub_distrib,N]
  rw [hh]
  have nz : N V ≠ 0 := N_pos.ne'
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (inf i s u h) hL)).trans_eq ?_
  field_simp
  ring

end IsingGraphCovers.Heat
