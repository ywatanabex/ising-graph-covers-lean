module
public import IsingGraphCovers.Paper03.RankOne
public import IsingGraphCovers.Paper03.LeeYang
public import IsingGraphCovers.Paper01.SplitSpin

/-! From the polynomial of a component to the uniform law on all wirings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Cycles
open Equiv Finset Polynomial Faces Residual Filter Topology
open scoped Classical
variable {n : ℕ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Graph V E}

def rootsTest (P : ℂ[X]) (d : ℕ) (f : ℂ → ℝ) := (P.roots.map f).sum / (d:ℝ)

def pieces (p : Nat.Partition n) (P : ℕ → ℂ[X]) :=
  ∏ j ∈ p.parts.toFinset, P j ^ p.parts.count j

theorem roots_factor (s : Finset ℕ) (Q : ℕ → ℂ[X]) (h : ∏ j ∈ s, Q j ≠ 0) (f : ℂ → ℝ) :
    (((∏ j ∈ s, Q j).roots).map f).sum = ∑ j ∈ s, ((Q j).roots.map f).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha] at h ⊢
    rw [roots_mul h,Multiset.map_add,Multiset.sum_add,ih (right_ne_zero_of_mul h),sum_insert ha]

theorem roots_pieces (p : Nat.Partition n) (P : ℕ → ℂ[X]) (hn : 0 < n)
    {d : ℕ} (hd : 0 < d) (h : pieces p P ≠ 0) (f : ℂ → ℝ) :
    rootsTest (pieces p P) (d*n) f =
      ∑ j ∈ p.parts.toFinset, profile p j * j * rootsTest (P j) (d*j) f := by
  rw [rootsTest,pieces,roots_factor _ _ h,Finset.sum_div]
  apply sum_congr rfl
  intro j hj
  have := p.parts_pos (Multiset.mem_toFinset.mp hj)
  rw [roots_pow,Multiset.map_nsmul,Multiset.sum_nsmul,nsmul_eq_mul,profile,rootsTest]
  push_cast
  field_simp

def fieldTest (G : Graph V E) (J : E → ℝ) (w : Wiring E n) (f : ℂ → ℝ) :=
  rootsTest ((G.lift w).activity (fun e => J e.1)) (Fintype.card V*n) f

theorem invariant (J : E → ℝ) (w : Wiring E n) (g : V → Perm (Fin n)) :
    fieldTest G J (G.relabel w g) = fieldTest G J w := by
  have h : (G.lift (G.relabel w g)).activity (fun e => J e.1) =
      (G.lift w).activity (fun e => J e.1) := by
    unfold Graph.activity
    symm
    apply Fintype.sum_equiv (pullSpin (onSheets g)).symm
    intro s
    have eq : Graph.plus s = Graph.plus ((pullSpin (onSheets g)).symm s) := by
      unfold Graph.plus
      apply Finset.card_bij' (fun i _ => onSheets g i) (fun i _ => (onSheets g).symm i)
      · intro i hi
        apply mem_filter.mpr
        exact ⟨mem_univ _, by simpa [pullSpin] using (mem_filter.mp hi).2⟩
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
      · intros; simp
      · intros; simp
    rw [eq]
    congr 5
    unfold Graph.cutWeight
    apply Fintype.sum_equiv (onSheets fun e => g (G.src e))
    rintro ⟨e,i⟩
    simp [pullSpin,onSheets,Graph.lift]
    split <;> simp_all only [ite_true,ite_false]
  unfold fieldTest
  rw [h]

variable [DecidableEq E] (T : RootedTree G)
variable {ι : Type}

/-- The only component input is a finite polynomial factorization, on
aligned wirings only. The tree and all labellings are integrated out. -/
theorem wiring_probability (hc : G.support.Connected) (hr : G.cycleRank = 1)
    (J : E → ℝ) (P : ℕ → ℂ[X]) (hn : 0 < n)
    (split : ∀ σ : Perm (Fin n),
      (G.lift (liftTuple T (fun _ => σ))).activity (fun e => J e.1) = pieces (shape σ) P)
    (f : ι → ℂ → ℝ) (b : ι → ℝ) (U : Set (ι → ℝ)) :
    mean univ (fun w : Wiring E n => if (fun i => fieldTest G J w (f i)) ∈ U then 1 else 0) =
      prob n (mixture (fun j i => rootsTest (P j) (Fintype.card V*j) (f i)) b) U := by
  have card := (chords T hc).trans hr
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp card
  let _ : Unique (Chord T) := u
  have hd : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  rw [align_invariant T _ (by intro w g; simp only [invariant]),mean,prob,card]
  unfold Residual.denom
  rw [pow_one, ← sum_boole]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.funUnique (Chord T) (Perm (Fin n))).symm
  intro σ
  have h : pieces (shape σ) P ≠ 0 := by rw [← split]; apply Graph.activity_ne_zero
  have e : (fun i => fieldTest G J (liftTuple T (fun _ => σ)) (f i)) =
      mixture (fun j i => rootsTest (P j) (Fintype.card V*j) (f i)) b (profile (shape σ)) := by
    ext i
    rw [fieldTest,split,roots_pieces _ _ hn hd h,mixture_finite hn]
  change _ = if (fun i => fieldTest G J (liftTuple T (fun _ => σ)) (f i)) ∈ U then _ else _
  rw [e]

end IsingGraphCovers.Cycles
