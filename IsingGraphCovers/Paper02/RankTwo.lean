module
public import IsingGraphCovers.Paper02.RateFloor
public import IsingGraphCovers.Paper02.Diamond

/-! Exact leading exponents for the two examples in Theorem A. The connected
rate uses the full-law denominator and the connectivity indicator as in Part I.
The normalization costs at most log m, which disappears at speed m log m. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set Faces Residual Orbits Hidden Bethe CycleLift
open scoped Topology Classical
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g : ℕ} {T : Finset E} {J t : ℝ}

abbrev P (G : Graph V E) (J : ℝ) :=
  pressure G 0 (fun _ => J)

theorem Small.strict (h : Small E g J) (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    Strict G (fun _ => J) 0 (P G J) := by
  unfold P
  rw [tree_eq _ h.pos.le h.bethe,← const_tree]
  exact strict_warm hc hr (fun _ => h.pos)

/-- Leave a shortest circuit fixed and rotate the other chord. -/
theorem fixed_floor (h : Small E g J) (hc : G.support.Connected) (hr : G.cycleRank = 2)
    (U : RootedTree G) (b : Chord U) (A : Finset E) (hne : A.Nonempty)
    (hev : IsEven G A) (hg : A.card = g) (hb : b.val ∉ A)
    {m : ℕ} (hm : 1 < m) (ht : 0 ≤ t) :
    t*cycleGain g J-1-1/m ≤ connectedRate G (fun _ => J) 0 (P G J) t m := by
  let u : Wiring (Chord U) m := fun d => if d.val = b.val then finRotate m else 1
  have tr : Single u := by
    refine ⟨hm.le,fun Q hp => (cyclic_single hm.le).2 Q ?_⟩
    intro _ i
    simpa [cyclic,u] using hp b i
  refine connected_line U hc hr hm ht u tr ?_
  have bound := weight_copies (G := G) (J := fun _ => J) (fun _ => h.pos) (liftTuple U u)
    hne hev (by
      intro e he
      have ne : e ≠ b.val := fun heq => hb (heq ▸ he)
      by_cases h : U.IsTreeEdge e <;> simp [liftTuple,RootedTree.alignedEquiv,h,u,ne])
  rw [P,tree_eq _ h.pos.le h.bethe,← const_tree]
  simpa only [Orbits.weight,Finset.prod_const,hg,cycleGain,Graph.gain,excessSum] using bound

theorem connected_diagram (F : Frame G T g) (hg : 1 ≤ g) (h : Small E g J)
    (hc : G.support.Connected) (hr : G.cycleRank = 2)
    (U : RootedTree G) (b : Chord U) (A : Finset E) (hne : A.Nonempty)
    (hev : IsEven G A) (hlen : A.card = g) (hb : b.val ∉ A)
    (ht : 0 ≤ t) :
    Tendsto (connectedRate G (fun _ => J) 0 (P G J) t) atTop
      (𝓝 (max 0 (t*cycleGain g J - 1))) := by
  have H := h.strict hc hr.ge
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases lt_max_iff.mp hz with hz|hz
    · filter_upwards [low_limit.eventually_const_lt hz,eventually_gt_atTop 1] with m x hm
      exact x.trans_le (range_bound hc hr.ge H ht hm).1
    have lim := tendsto_const_nhds (x := t*cycleGain g J - 1) |>.sub
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at lim
    filter_upwards [lim.eventually_const_lt hz,eventually_gt_atTop 1] with m x hm
    exact x.trans_le (fixed_floor h hc hr U b A hne hev hlen hb hm ht)
  let f := fun m (w : Wiring E m) =>
    if (G.lift w).support.Connected then exp (t*log m*G.gain (fun _ => J) 0 (P G J) w) else 0
  rw [← one_mul (max _ _)]
  refine upper_rate (G := G) (F := f) (R₀ := g) (C := 2*Fintype.card E) (hc := h.decay hg)
    ?_ (fun _ _ => rfl) ?_
  · intro n hn
    have hl := log_pos (show (1:ℝ) < n by exact_mod_cast hn)
    exact lt_of_lt_of_le (one_div_pos.mpr (by positivity))
      (indicator_lower hc hr.ge H hn.le (mul_nonneg ht hl.le))
  intro n hn w hp R hR
  have con : (G.lift w).support.Connected := by
    by_contra bad
    simp [f,bad] at hp
  have rank : Fintype.card E = Fintype.card V + 1 := by
    rw [Graph.cycleRank, Graph.components,SimpleGraph.card_connectedComponent_eq_one_iff.mpr hc] at hr
    omega
  constructor
  · rw [one_mul]
    have hh := connected_capacity con R
    rw [rank,Nat.add_mul,one_mul] at hh
    exact_mod_cast (by omega : capacity G w R ≤ n+1)
  unfold f
  rw [ite_eq_left con,exp_le_exp]
  have no := connected_no_section hc hr.ge hn con
  exact mul_le_mul_of_nonneg_left (F.bound hg h w (fun _ e _ => F.escape no e) R hR)
    (mul_nonneg ht (log_nonneg (by exact_mod_cast hn.le)))

theorem threshold {f : ℝ → ℕ → ℝ} {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (lim : ∀ t ≥ (0:ℝ), Tendsto (f t) atTop (𝓝 (k*max 0 (t*a-1)))) :
    sSup {t | 0 ≤ t ∧ limsup (f t) atTop = 0} = 1/a := by
  apply IsGreatest.csSup_eq
  have h0 : 0 ≤ 1/a := (one_div_pos.mpr ha).le
  constructor
  · exact ⟨h0,by rw [(lim _ h0).limsup_eq,one_div_mul_cancel ha.ne',sub_self,max_self,mul_zero]⟩
  intro t ht
  obtain ⟨lo,eq⟩ := ht
  rw [(lim t lo).limsup_eq,mul_eq_zero] at eq
  exact (le_div_iff₀ ha).mpr (sub_nonpos.mp ((le_max_right ..).trans_eq (eq.resolve_left hk.ne')))

theorem short_diagram (F : Frame G T g) (hg : 1 ≤ g) (h : Small E g J)
    (hc : G.support.Connected) (hr : G.cycleRank = 2)
    (U : RootedTree G) (only : ∀ A, IsCircuit G A → A.card = g)
    (gap : G.excess (fun _ => J) 0 (P G J) = 2*cycleGain g J) (ht : 0 ≤ t) :
    Tendsto (G.leading (fun _ => J) 0 (P G J) t) atTop
      (𝓝 (2*max 0 (t*cycleGain g J-1))) := by
  have H := h.strict hc hr.ge
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases le_total 0 (t*cycleGain g J-1) with pos|neg
    · rw [max_eq_right pos] at hz
      filter_upwards [eventually_gt_atTop 1] with n hn
      have hi := identity_line U hc hn (fun _ => J) 0 (P G J) t
      rw [hr,gap,Nat.cast_ofNat] at hi
      linarith
    rw [max_eq_left neg,mul_zero] at hz
    filter_upwards [low_limit.eventually_const_lt hz,eventually_gt_atTop 1] with n x hn
    have b := range_bound hc hr.ge H ht hn
    exact x.trans_le (b.1.trans b.2.1)
  let f := fun n (w : Wiring E n) => exp (t*log n*G.gain (fun _ => J) 0 (P G J) w)
  have eq (n) : mean Finset.univ (f n) = exp (G.logMoment (fun _ => J) 0 (P G J) t n) := by
    rw [Graph.logMoment,exp_centered]
    rfl
  refine upper_rate (G := G) (F := f) (R₀ := g) (C := 2*Fintype.card E) (hc := h.decay hg)
    (fun n _ => by rw [eq]; exact exp_pos _) (fun n _ => by rw [eq,log_exp]; rfl) ?_
  intro n hn w _ R hR
  constructor
  · have hcap := capacity_rank U hc w R
    rw [hr] at hcap
    exact_mod_cast (by omega : capacity G w R ≤ 2*n+1)
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht (log_nonneg (by exact_mod_cast hn.le)))
  apply F.bound hg h w _ R hR
  intro l _ C he ne sub
  obtain ⟨hc',hcard,_⟩ := single_projection (l := l) he
    (fun a ha => (Finset.mem_filter.mp (sub ha)).2)
  exact ne (hcard.symm.trans (only _ hc'))

end IsingGraphCovers.Circuit

namespace IsingGraphCovers.Triangles
open Circuit Orbits Ensemble Filter Real Set Faces Residual
open scoped Topology

def ConnectedLaw {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E) (J : ℝ) : Prop :=
  sigma G (fun _ => J) 0 (P G J) = 1/cycleGain 3 J ∧
  ∀ t ≥ (0:ℝ), Tendsto (connectedRate G (fun _ => J) 0 (P G J) t) atTop
    (𝓝 (max 0 (t*cycleGain 3 J-1)))

def BowtieLaw (J : ℝ) : Prop :=
  tau bowtie (fun _ => J) 0 (P bowtie J) = 1/cycleGain 3 J ∧
  ∀ t ≥ (0:ℝ), Tendsto (bowtie.leading (fun _ => J) 0 (P bowtie J) t) atTop
    (𝓝 (2*max 0 (t*cycleGain 3 J-1)))

theorem rank_two :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      BowtieLaw J ∧ ConnectedLaw bowtie J ∧ DiamondLaw J ∧ ConnectedLaw diamond J := by
  obtain ⟨jb,hb,b⟩ := small_interval (Fin 6) 3
  obtain ⟨jd,hd,d⟩ := small_interval (Fin 5) 3
  refine ⟨min jb jd,lt_min hb hd,?_⟩
  rintro J ⟨pos,hle⟩
  have B := b J ⟨pos,(le_min_iff.mp hle).1⟩
  have D := d J ⟨pos,(le_min_iff.mp hle).2⟩
  have l := fun t (ht : (0:ℝ) ≤ t) =>
    short_diagram bFrame (by decide) B bConn bRank bTree bShort (bExcess B) ht
  have x := fun t (ht : (0:ℝ) ≤ t) =>
    connected_diagram bFrame (by decide) B bConn bRank bTree
      ⟨5,by unfold RootedTree.IsTreeEdge; decide⟩ {0,1,4}
      (by simp) (by decide) (by decide) (by decide) ht
  have y := fun t (ht : (0:ℝ) ≤ t) =>
    connected_diagram dFrame (by decide) D dConn dRank dTree
      ⟨4,by unfold RootedTree.IsTreeEdge; decide⟩ {0,1,3}
      (by simp) (by decide) (by decide) (by decide) ht
  refine ⟨⟨threshold B.gain_pos zero_lt_two l,l⟩,⟨?_,x⟩,diamond_at D,⟨?_,y⟩⟩
  · unfold sigma
    apply threshold B.gain_pos one_pos
    simpa using x
  · unfold sigma
    apply threshold D.gain_pos one_pos
    simpa using y

end IsingGraphCovers.Triangles
