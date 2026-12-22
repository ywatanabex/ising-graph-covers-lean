module
public import IsingGraphCovers.Paper02.RankTwo

/-! Part II, cycle polynomials. A fixed set of chords allows an independent
choice of an even subgraph on each sheet. All other chords remain free. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Finset CycleLift Orbits Faces Residual
open scoped Classical
variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {g m : ℕ} {J t : ℝ}

omit [Fintype V] in
theorem sheet_gas (w : Wiring E m) (S : Finset (Finset E))
    (he : ∀ A ∈ S, IsEven G A) (hw : ∀ A ∈ S, ∀ e ∈ A, w e = 1) (ht : 0 ≤ t) :
    (∑ A ∈ S, t^A.card)^m ≤ gas (G.lift w) t := by
  let f (x : Fin m → Finset E) := univ.biUnion fun i => x i ×ˢ ({i} : Finset (Fin m))
  have mem (x : Fin m → Finset E) (e : E) (i : Fin m) : (e,i) ∈ f x ↔ e ∈ x i := by
    simp [f]
  have eq : (∑ A ∈ S, t^A.card)^m = ∏ _ : Fin m, ∑ A ∈ S, t^A.card := by simp
  rw [eq,prod_univ_sum (fun _ : Fin m => S) (fun _ (A : Finset E) => t^A.card),gas]
  refine sum_le_sum_of_injOn f ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro x _ y _ e
    funext i
    ext a
    rw [← mem,← mem,e]
  · intro B hB
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    have hx' := Fintype.mem_piFinset.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨v,i⟩
    have a : ((f x).filter fun p => (G.lift w).src p = (v,i)) =
        ((x i).filter (fun e => G.src e = v)) ×ˢ ({i} : Finset (Fin m)) := by
      ext ⟨e,j⟩
      by_cases h : j = i
      · simp [mem,Graph.lift,h]
      simp [mem,Graph.lift,h,Ne.symm h]
    have b : ((f x).filter fun p => (G.lift w).dst p = (v,i)) =
        ((x i).filter (fun e => G.dst e = v)) ×ˢ ({i} : Finset (Fin m)) := by
      ext ⟨e,j⟩
      by_cases h : j = i
      · subst j
        by_cases u : e ∈ x i
        · simp [mem,Graph.lift,u,hw _ (hx' i) e u]
        simp [mem,u]
      by_cases u : e ∈ x j
      · simp [mem,Graph.lift,u,hw _ (hx' j) e u,h,Ne.symm h]
      simp [mem,Ne.symm h,u]
    rw [degree,a,b,card_product,card_product,card_singleton,mul_one,mul_one]
    exact he _ (hx' i) v
  intro x _
  have dj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun i => x i ×ˢ ({i} : Finset (Fin m))) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a ha hb
    exact ne ((mem_singleton.mp (mem_product.mp ha).2).symm.trans
      (mem_singleton.mp (mem_product.mp hb).2))
  simp only [f,card_biUnion dj,card_product,card_singleton,mul_one,prod_pow_eq_pow_sum,le_refl]

theorem fixed_cost {D : Type} [Fintype D] [DecidableEq D] (K : Finset D)
    (f : Wiring D m → ℝ) (hf : ∀ w, 0 ≤ f w) {a : ℝ}
    (low : ∀ w, (∀ d ∈ K, w d = 1) → exp (a*m*log m) ≤ f w) :
    exp ((a-K.card)*(m*log m)) ≤ mean univ f := by
  let L := Kᶜ
  let u (w : Wiring ↥L m) (d : D) := if h : d ∈ L then w ⟨d,h⟩ else 1
  have inj : Function.Injective u := by
    intro v w e
    funext d
    simpa [u,d.property] using congrFun e d.val
  rw [mean,denom,le_div_iff₀ (by positivity)]
  refine le_trans (b := ∑ _ : Wiring ↥L m, exp (a*m*log m)) ?_
    (sum_le_sum_of_injOn u inj.injOn (subset_univ _) (fun w _ => low (u w) (by
      intro d hd; simp [u,L,hd])) (fun x _ _ => hf x))
  have hcard : Fintype.card (Wiring ↥L m) = m.factorial ^ L.card := by
    simp [Wiring,Fintype.card_perm]
  rw [sum_const,card_univ,hcard,nsmul_eq_mul,Nat.cast_pow,← log_le_log_iff
    (by positivity) (by positivity), log_mul (exp_pos _).ne' (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,log_pow,log_pow]
  have hc : (K.card : ℝ) + L.card = Fintype.card D := by exact_mod_cast card_add_card_compl K
  rw [← hc]
  linarith [mul_le_mul_of_nonneg_left (factorial_gap m).2 (Nat.cast_nonneg (α := ℝ) K.card)]

theorem aligned_floor (U : RootedTree G) (h : Small E g J)
    (K : Finset (Chord U)) (S : Finset (Finset E)) (he : ∀ A ∈ S, IsEven G A)
    (hs : ∀ A ∈ S, ∀ d : Chord U, d.val ∈ A → d ∈ K)
    (hp : 0 < ∑ A ∈ S, (tanh J)^A.card) (w : Wiring (Chord U) m)
    (hw : ∀ d ∈ K, w d = 1) :
    m * log (∑ A ∈ S, (tanh J)^A.card) ≤
      G.gain (fun _ => J) 0 (treePressure G J) (liftTuple U w) := by
  have eq : ∀ A ∈ S, ∀ e ∈ A, liftTuple U w e = 1 := by
    intro A hA e he
    by_cases u : U.IsTreeEdge e
    · simp [liftTuple,RootedTree.alignedEquiv,u]
    simp [liftTuple,RootedTree.alignedEquiv,u,hw _ (hs A hA ⟨e,u⟩ he)]
  have a := sheet_gas (G := G) _ S he eq h.pos.le
  rw [← factor_cover,← exp_log hp,← exp_natCast_mul,exp_le_exp] at a
  exact a

theorem polynomial_floor (U : RootedTree G) (h : Small E g J) (ht : 0 ≤ t)
    (K : Finset (Chord U)) (S : Finset (Finset E)) (he : ∀ A ∈ S, IsEven G A)
    (hs : ∀ A ∈ S, ∀ d : Chord U, d.val ∈ A → d ∈ K)
    (hp : 0 < ∑ A ∈ S, (tanh J)^A.card) (hm : 1 < m) :
    t*log (∑ A ∈ S, (tanh J)^A.card) - K.card ≤ G.leading (fun _ => J) 0 (P G J) t m := by
  have h1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith
  rw [Graph.leading,le_div_iff₀ (mul_pos hpos (log_pos h1)),← exp_le_exp,
    Graph.logMoment,exp_centered,align_mean (fun _ => J) 0 U (fun z => exp (t*log m * (log z - m*P G J)))]
  refine fixed_cost (m := m) K _ (fun _ => (exp_pos _).le) ?_
  intro w hw
  have a := aligned_floor U h K S he hs hp w hw
  rw [exp_le_exp,P,Bethe.tree_eq _ h.pos.le h.bethe]
  unfold Graph.gain at a
  apply le_trans _ (mul_le_mul_of_nonneg_left a (mul_nonneg ht (log_pos h1).le))
  exact le_of_eq (by ring)

end IsingGraphCovers.Circuit
