module
public import IsingGraphCovers.Paper02.SheetGas

/-! When at least one chord is free, transitivity costs at most a factor m.
This gives the same polynomial lower bound at leading order on connected
covers, without an assumption of uniformity in the degree. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Finset CycleLift Orbits Faces Residual Filter
open scoped Classical Topology
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g m : ℕ} {J t : ℝ}

theorem free_cost {D : Type} [Fintype D] [DecidableEq D] (K : Finset D)
    (hk : K.card < Fintype.card D) (hm : 1 < m)
    (f : Wiring D m → ℝ) (hf : ∀ w, 0 ≤ f w) {a : ℝ}
    (low : ∀ w, (∀ d ∈ K, w d = 1) → exp (a*m*log m) ≤ f w) :
    exp ((a-K.card-1/m)*(m*log m)) ≤ mean (transitive D m) f := by
  let L := Kᶜ
  let u (w : Wiring ↥L m) (d : D) := if h : d ∈ L then w ⟨d,h⟩ else 1
  have inj : Function.Injective u := by
    intro v w e
    funext d
    simpa [u,d.property] using congrFun e d.val
  have sub : (transitive ↥L m).image u ⊆ transitive D m := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    refine mem_filter.mpr ⟨mem_univ _,hm.le,fun Q hQ => (mem_filter.mp hw).2.2 Q ?_⟩
    intro b i
    simpa [u,b.property] using hQ b.val i
  have le : (m.factorial:ℝ)^L.card ≤ (transitive ↥L m).card * (m:ℝ) := by
    have n : L.card > 0 := by unfold L; rw [card_compl]; omega
    obtain ⟨e,he⟩ := card_pos.mp n
    have c := connected_count (⟨e,he⟩ : ↥L) (by omega : 0 < m)
    rw [Fintype.card_coe] at c
    exact_mod_cast c
  rw [mean,denom,le_div_iff₀ (by positivity)]
  refine le_trans (b := ∑ _ ∈ transitive ↥L m, exp (a*m*log m)) ?_
    (sum_le_sum_of_injOn u inj.injOn sub (fun w _ => low (u w) (by
      intro d hd; simp [u,L,hd])) (fun x _ _ => hf x))
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((div_le_iff₀ mp).mpr le) (exp_pos _).le)
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (exp_pos _).ne' (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_div (by positivity) mp.ne',log_exp,log_exp,
    log_pow,log_pow,sub_mul,← mul_assoc (1/(m:ℝ)),one_div,inv_mul_cancel₀ mp.ne']
  have hc : (K.card : ℝ) + L.card = Fintype.card D := by exact_mod_cast card_add_card_compl K
  rw [← hc]
  linarith [mul_le_mul_of_nonneg_left (factorial_gap m).2 (Nat.cast_nonneg (α := ℝ) K.card)]

theorem free_floor (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (U : RootedTree G) (h : Small E g J) (ht : 0 ≤ t)
    (K : Finset (Chord U)) (hk : K.card < Fintype.card (Chord U))
    (S : Finset (Finset E)) (he : ∀ A ∈ S, IsEven G A)
    (hs : ∀ A ∈ S, ∀ d : Chord U, d.val ∈ A → d ∈ K)
    (hp : 0 < ∑ A ∈ S, (tanh J)^A.card) (hm : 1 < m) :
    t*log (∑ A ∈ S, (tanh J)^A.card) - K.card - 1/m ≤
      connectedRate G (fun _ => J) 0 (P G J) t m := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith
  rw [connectedRate,le_div_iff₀ (mul_pos hpos (log_pos h1)),← exp_le_exp,
    exp_log (lt_of_lt_of_le (one_div_pos.mpr hpos) (indicator_lower
      (G := G) (J := fun _ => J) (h := 0) (pB := P G J) hc
      hr (h.strict hc hr) hm.le (mul_nonneg ht (log_pos h1).le))),
    indicator_aligned U]
  refine free_cost K hk hm _ (fun _ => (exp_pos _).le) ?_
  intro w hw
  have a := aligned_floor U h K S he hs hp w hw
  rw [exp_le_exp,P,Bethe.tree_eq _ h.pos.le h.bethe]
  unfold Graph.gain at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (mul_nonneg ht (log_pos h1).le))
  exact le_of_eq (by ring)

theorem free_threshold (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (U : RootedTree G) (h : Small E g J)
    (K : Finset (Chord U)) (hk : K.card < G.cycleRank)
    (S : Finset (Finset E)) (he : ∀ A ∈ S, IsEven G A)
    (hs : ∀ A ∈ S, ∀ d : Chord U, d.val ∈ A → d ∈ K)
    (hp : 1 < ∑ A ∈ S, (tanh J)^A.card) :
    sigma G (fun _ => J) 0 (P G J) ≤ K.card / log (∑ A ∈ S, (tanh J)^A.card) := by
  have H := h.strict hc hr
  have lim {s : ℝ} (ht : 0 ≤ s) :=
    (connected_flat hc hr H ht).trans (flat_limit (by
      filter_upwards [eventually_gt_atTop 1] with n hn
      exact (range_bound hc hr H ht hn).1))
  apply csSup_le
  · refine ⟨0,le_rfl,(lim le_rfl).mpr ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low_limit tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 1] with m hm
      exact (range_bound hc hr H le_rfl hm).1
    filter_upwards [eventually_gt_atTop 1] with m hm
    have b := range_bound hc hr H le_rfl hm
    simpa using b.2.1.trans b.2.2
  rintro t ⟨ht,hl⟩
  apply (le_div_iff₀ (log_pos hp)).mpr
  apply sub_nonpos.mp
  have x := (tendsto_const_nhds (x := t*log (∑ A ∈ S, (tanh J)^A.card) - K.card)).sub
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at x
  apply le_of_tendsto_of_tendsto x ((lim ht).mp hl)
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact free_floor hc hr U h ht K (by rwa [Residual.chords U hc]) S he hs (one_pos.trans hp) hm

end IsingGraphCovers.Circuit
