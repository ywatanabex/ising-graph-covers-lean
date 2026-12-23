module
public import IsingGraphCovers.Paper03.Mixture

/-! Contraction of the uniform permutation law at speed log(n!).
Open and closed bounds use arbitrary strict exponential slack, so no
convention about the logarithm of a zero probability is needed. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Real Finset Filter Topology Equiv
open scoped Classical
variable {n : ℕ} {X : Type} [TopologicalSpace X]

def speed (n : ℕ) := log (n.factorial:ℝ)

theorem speed_nonneg (n : ℕ) : 0 ≤ speed n :=
  log_nonneg (by exact_mod_cast Nat.factorial_pos n)

theorem negligible {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*n ≤ ε * speed n := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (C/ε+1))] with n hn
  change C/ε+1 ≤ log n at hn
  have b := (div_le_iff₀ he).mp (show C/ε ≤ log n - 1 by linarith)
  unfold speed
  linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (Residual.factorial_gap n).1 he.le]

private theorem estimate (p : Nat.Partition n) (hn : 0 < n) :
    let L := cost (profile p) * speed n
    L - 4*n ≤ log (denom p.parts : ℝ) ∧ log (denom p.parts : ℝ) ≤ L + n := by
  have hp : 0 < (n:ℝ) := by positivity
  have k : p.parts.card ≤ n := by
    apply le_trans _ (mass p).le
    rw [← Multiset.toFinset_sum_count_eq p.parts]
    exact sum_le_sum fun j hj => Nat.le_mul_of_pos_right _ (p.parts_pos (Multiset.mem_toFinset.mp hj))
  have a : cost (profile p) ≤ 1 := by rw [cost_profile,div_le_iff₀ hp,one_mul]; exact_mod_cast k
  have b : 0 ≤ cost (profile p) := by rw [cost_profile]; positivity
  have eq : cost (profile p) * (n * log n) = p.parts.card * log n := by
    rw [cost_profile]; field_simp
  have lo := mul_le_mul_of_nonneg_left (Residual.factorial_gap n).1 b
  have hi := mul_le_mul_of_nonneg_left (Residual.factorial_gap n).2 b
  dsimp only [speed]
  constructor <;> linarith [(uniform_error p).1,(uniform_error p).2,mul_le_mul_of_nonneg_right a hp.le]

theorem type_probability (p : Nat.Partition n) :
    (#{σ : Perm (Fin n) | shape σ = p} : ℝ) =
      n.factorial * exp (- log (denom p.parts : ℝ)) := by
  have h := exact_count p
  have d : 0 < denom p.parts := Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at h; exact (Nat.factorial_ne_zero n) h.symm)
  rw [exp_neg,exp_log (by positivity),← div_eq_mul_inv,eq_div_iff (by positivity)]
  exact_mod_cast h

def prob (n : ℕ) (F : (ℕ → ℝ) → X) (U : Set X) :=
  (#{σ : Perm (Fin n) | F (profile (shape σ)) ∈ U} : ℝ) / n.factorial

omit [TopologicalSpace X] in
theorem upper {F : (ℕ → ℝ) → X} {U : Set X} {a : ℝ}
    (ha : ∀ y ∈ space, F y ∈ U → a ≤ cost y) (hn : 0 < n) :
    prob n F U ≤ exp (-a * speed n + 5*n) := by
  let S := univ.filter (fun p : Nat.Partition n => F (profile p) ∈ U)
  let T := fun p : Nat.Partition n => univ.filter (fun σ : Perm (Fin n) => shape σ = p)
  have h : univ.filter (fun σ : Perm (Fin n) => F (profile (shape σ)) ∈ U) ⊆ S.biUnion T := by
    intro σ hσ
    exact mem_biUnion.mpr ⟨shape σ,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hσ).2⟩,by simp [T]⟩
  rw [prob,div_le_iff₀ (by positivity)]
  have bound : (S.card:ℝ) ≤ exp n := by
    have q : S.card ≤ 2^n := (card_le_univ _).trans (num_types _)
    calc
      _ ≤ (2:ℝ)^n := by exact_mod_cast q
      _ ≤ exp n := by
        rw [← exp_log (show 0 < (2:ℝ)^n by positivity),log_pow,exp_le_exp]
        exact mul_le_of_le_one_right (by positivity) (by
          linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  calc
    _ ≤ ((∑ p ∈ S, (T p).card : ℕ) : ℝ) := Nat.cast_le.mpr ((card_le_card h).trans card_biUnion_le)
    _ ≤ ∑ _p ∈ S, (n.factorial:ℝ) * exp (-a * speed n + 4*n) := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro p hp
      unfold T
      rw [type_probability]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      linarith [(estimate p hn).1,mul_le_mul_of_nonneg_right
        (ha _ (profile_mem p) (mem_filter.mp hp).2) (speed_nonneg n)]
    _ ≤ exp n * (n.factorial * exp (-a * speed n + 4*n)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [mul_left_comm,← exp_add]; ring_nf

/-- The rate is the minimum cost over the fibre, infinite off the image.
The first clause gives its compact sublevels, the second attainment. -/
structure LDP (F : (ℕ → ℝ) → X) : Prop where
  good (a : ℝ) : IsCompact (F '' {y | y ∈ space ∧ cost y ≤ a})
  minimum (z : X) (h : z ∈ F '' space) :
    ∃ y ∈ space, F y = z ∧ ∀ x ∈ space, F x = z → cost y ≤ cost x
  closed (U : Set X) (hU : IsClosed U) (a : ℝ) (ha : ∀ y ∈ space, F y ∈ U → a ≤ cost y)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, prob n F U ≤ exp ((-a + ε) * speed n)
  opened (U : Set X) (hU : IsOpen U) (y : ℕ → ℝ) (hy : y ∈ space) (h : F y ∈ U)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, exp ((-cost y - ε) * speed n) ≤ prob n F U

theorem contraction [T2Space X] {F : (ℕ → ℝ) → X} (hF : ContinuousOn F space) : LDP F := by
  let _ : CompactSpace space := isCompact_iff_compactSpace.mp compact
  have cf := continuousOn_iff_continuous_domRestrict.mp hF
  have cc := continuousOn_iff_continuous_domRestrict.mp cost_continuous
  constructor
  · intro a
    have k := (isClosed_le cc (continuous_const (y := a))).isCompact.image cf
    convert k using 1
    ext z
    simp [Set.mem_image,Subtype.exists,and_comm]
  · rintro z ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hmin⟩ := (isClosed_eq cf (continuous_const (y := F y))).isCompact.exists_isMinOn
      ⟨⟨y,hy⟩,rfl⟩ cc.continuousOn
    exact ⟨x,x.2,hx,fun w hw e => hmin (a := ⟨w,hw⟩) e⟩
  · intro U _ a ha ε he
    filter_upwards [negligible he 5,eventually_gt_atTop 0] with n hn hp
    exact (upper ha hp).trans (exp_le_exp.mpr (by linarith))
  intro U hU y hy h ε he
  have a := (tendsto_nhdsWithin_iff.mpr ⟨recovery hy,
    Eventually.of_forall fun n => profile_mem (realize hy n)⟩)
  have b := (hF y hy).tendsto.comp a
  have c := (cost_continuous y hy).tendsto.comp a
  filter_upwards [b.eventually (hU.mem_nhds h),c.eventually_lt_const
    (show cost y < cost y+ε/2 by linarith),negligible (half_pos he) 1,
    eventually_gt_atTop 0] with n hn hc hn' hp
  let p := realize hy n
  change F (profile p) ∈ U at hn
  change cost (profile p) < _ at hc
  rw [prob,le_div_iff₀ (by positivity)]
  have sub : univ.filter (fun σ : Perm (Fin n) => shape σ = p) ⊆
      univ.filter (fun σ : Perm (Fin n) => F (profile (shape σ)) ∈ U) := by
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _,by rwa [(mem_filter.mp hσ).2]⟩
  apply le_trans _ (Nat.cast_le.mpr (card_le_card sub))
  rw [type_probability,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [(estimate p hp).2,mul_le_mul_of_nonneg_right hc.le (speed_nonneg n)]

theorem rank_one {ι : Type} {v : ℕ → ι → ℝ} {b : ι → ℝ} (hv : Tendsto v atTop (𝓝 b)) :
    LDP (mixture v b) := contraction (mixture_continuous hv)

end IsingGraphCovers.Cycles
