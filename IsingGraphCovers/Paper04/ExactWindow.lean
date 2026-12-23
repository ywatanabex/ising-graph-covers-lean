module
public import IsingGraphCovers.Paper04.Median

/-! The exact all-tetrahedral median. Moving offsets are allowed in both
the logistic law and the joint law of pressure and sheet fraction. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Real Ensemble Filter Set
open scoped Classical Topology
variable {J x s : ℝ} {p q u : ℕ → ℝ}

theorem profile_eq (J x s : ℝ) :
    profile J x s = 1/(1+exp (-s*(gain J*(1-x)))) := by
  rw [profile,neg_mul,exp_neg]
  have := exp_pos (s*(gain J*(1-x)))
  field_simp
  ring

private theorem moving {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (mono : ∀ᶠ n in atTop, StrictMono (f n)) (conv : ∀ z, Tendsto
      (fun n => f n (p n + z / size n)) atTop (𝓝 (g z)))
    (cont : Continuous g) (hu : Tendsto (fun n => size n*(u n-p n)) atTop (𝓝 s)) :
    Tendsto (fun n => f n (u n)) atTop (𝓝 (g s)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have h : Tendsto g (𝓝[<] s) (𝓝 (g s)) :=
      cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨z,hz,hb'⟩ :=
      ((show ∀ᶠ z in 𝓝[<] s, z < s from self_mem_nhdsWithin).and (h.eventually_const_lt hb)).exists
    filter_upwards [mono,hu.eventually_const_lt hz,(conv z).eventually_const_lt hb']
      with n hn a b'
    refine b'.trans (hn ?_)
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (size_pos n),mul_comm]
    exact a
  have h : Tendsto g (𝓝[>] s) (𝓝 (g s)) :=
    cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨z,hz,hb'⟩ :=
    ((show ∀ᶠ z in 𝓝[>] s, s < z from self_mem_nhdsWithin).and (h.eventually_lt_const hb)).exists
  filter_upwards [mono,hu.eventually_lt_const hz,(conv z).eventually_lt_const hb']
    with n hn a b'
  refine lt_trans (hn ?_) b'
  rw [add_comm,← sub_lt_iff_lt_add,lt_div_iff₀ (size_pos n),mul_comm]
  exact a

private theorem shifted {J x θ : ℝ} (H : Endpoint J) (jump : Jump J x)
    (ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J)) (hp : Peaks.Half (covers J) θ p)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s)) :
    Tendsto (fun n => size n*(u n-p n)) atTop (𝓝 s) := by
  have h := hu.add (H.equivalent jump ht hp hq)
  rw [add_zero] at h
  exact h.congr fun n => by ring

theorem Endpoint.mass_window (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s)) :
    Tendsto (fun n => mass J n (u n)) atTop (𝓝 (profile J x s)) := by
  obtain ⟨θ,l,r⟩ := exists_between jump.peaks.lt
  have ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J) := ⟨l,r⟩
  obtain ⟨p,hp⟩ := jump.peaks.centers ht
  refine moving (f := mass J) (g := profile J x) ?_ (H.profile_at_cut jump ht hp)
    ?_ (shifted H jump ht hp hq hu)
  · exact (eventually_ge_atTop 1).mono fun _ hn => H.strict hn
  unfold profile
  fun_prop (disch := intro; positivity)

/-- The logistic formula at the precise center of Theorem B. -/
theorem Endpoint.logistic (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) (s : ℝ) :
    Tendsto (fun n => mass J n (q n+s/size n)) atTop
      (𝓝 (1/(1+exp (-s*(gain J*(1-x)))))) := by
  rw [← profile_eq]
  apply H.mass_window jump hq
  exact tendsto_const_nhds.congr fun n => by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (size_pos n).ne']

theorem Endpoint.pressure_window (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s))
    {τ : ℝ} (hτ : τ ∈ Ioo (P J+gain J*x) (P J+gain J)) :
    Tendsto (fun n => (covers J n).eventMass (u n) ((covers J n).region (Ioi τ)))
      atTop (𝓝 (profile J x s)) := by
  obtain ⟨p,hp⟩ := jump.peaks.centers hτ
  refine moving (f := fun n q => (covers J n).eventMass q ((covers J n).region (Ioi τ)))
    (g := profile J x) (jump.peaks.strict hτ) (fun z => ?_) ?_ (shifted H jump hτ hp hq hu)
  · have a := jump.peaks.logistic hτ hp hτ z
    rw [show P J+gain J-(P J+gain J*x) = gain J*(1-x) by ring] at a
    exact a
  unfold profile
  fun_prop (disch := intro; positivity)

theorem Endpoint.joint_window (H : Endpoint J) (jump : Jump J x)
    (hq : Exact J q) (hu : Tendsto (fun n => size n*(u n-q n)) atTop (𝓝 s))
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => mean J f n (u n)) atTop
      (𝓝 ((1-profile J x s)*f (x,x) + profile J x s*f (1,1))) := by
  obtain ⟨θ,l,r⟩ := exists_between jump.peaks.lt
  have ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J) := ⟨l,r⟩
  obtain ⟨p,hp⟩ := jump.peaks.centers ht
  have h := H.toLaw.sheet_window jump ht hp (shifted H jump ht hp hq hu) hf
  have eq : (f (x,x) + exp (s*(gain J*(1-x))) * f (1,1)) /
      (1+exp (s*(gain J*(1-x)))) =
      (1-profile J x s)*f (x,x) + profile J x s*f (1,1) := by
    unfold profile
    field_simp
    ring
  rw [eq] at h
  refine h.congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (size_pos n).ne',add_sub_cancel]

end IsingGraphCovers.Tetrahedron
