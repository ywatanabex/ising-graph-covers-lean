module
public import IsingGraphCovers.Paper01.ColdPieces

/-! Part I §2. Binary local polytope, Bethe functional and attainment. The
coordinates are p_v = P(+), q_e = P(++). Boundary tables are included. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Bethe
open Real Filter Set
open scoped Topology Classical

abbrev Table (V E : Type) := (V → ℝ) × (E → ℝ)

variable {V E : Type} (G : Graph V E)

def feasible : Set (Table V E) :=
  (Icc 0 1 ×ˢ Icc 0 1) ∩
  ⋂ e, {b | b.2 e ≤ b.1 (G.src e)} ∩ {b | b.2 e ≤ b.1 (G.dst e)} ∩
    {b | b.1 (G.src e) + b.1 (G.dst e) ≤ 1 + b.2 e}

def ent (x : ℝ) := -(x * log x)
def binary (x : ℝ) := ent x + ent (1-x)
def joint (x y q : ℝ) := ent q + ent (x-q) + ent (y-q) + ent (1-x-y+q)

def disagree (b : Table V E) (e : E) :=
  (b.1 (G.src e)-b.2 e) + (b.1 (G.dst e)-b.2 e)

theorem offdiag {b : Table V E} (hb : b ∈ feasible G) (e : E) :
    0 ≤ b.1 (G.src e)-b.2 e ∧ 0 ≤ b.1 (G.dst e)-b.2 e :=
  ⟨sub_nonneg.mpr (mem_iInter.mp hb.2 e).1.1, sub_nonneg.mpr (mem_iInter.mp hb.2 e).1.2⟩

theorem disagree_nn {b : Table V E} (hb : b ∈ feasible G) (e : E) :
    0 ≤ disagree G b e := add_nonneg (offdiag G hb e).1 (offdiag G hb e).2

variable [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem compact : IsCompact (feasible G) := by
  unfold feasible
  apply (isCompact_Icc.prod isCompact_Icc).inter_right
  apply isClosed_iInter
  intro e
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))

def entropy (b : Table V E) :=
  (∑ v, binary (b.1 v)) + ∑ e,
    (joint (b.1 (G.src e)) (b.1 (G.dst e)) (b.2 e)
      - binary (b.1 (G.src e)) - binary (b.1 (G.dst e)))

def objective (h : ℝ) (J : E → ℝ) (b : Table V E) :=
  (∑ e, J e) + (∑ v, h*(2*b.1 v-1)) + entropy G b -
    2 * ∑ e, J e * disagree G b e

def pressure (h : ℝ) (J : E → ℝ) := sSup (objective G h J '' feasible G)

@[fun_prop] theorem cont_ent : Continuous ent := continuous_mul_log.neg

theorem cont_entropy : Continuous (entropy G) := by
  unfold entropy joint binary
  fun_prop

omit [Fintype V] [Fintype E] in
private theorem extreme (x : ℝ) (hx : x = 0 ∨ x = 1) :
    ((fun _ => x), (fun _ => x)) ∈ feasible G := by
  rcases hx with rfl|rfl <;> simp [feasible,Pi.le_def]

theorem maximum (h : ℝ) (J : E → ℝ) :
    IsGreatest (objective G h J '' feasible G) (pressure G h J) := by
  have hc : Continuous (objective G h J) := by
    have he := cont_entropy G
    unfold objective disagree
    fun_prop
  obtain ⟨x,hx,hm⟩ := (compact G).exists_isMaxOn ⟨_,extreme G 0 (Or.inl rfl)⟩ hc.continuousOn
  have hg : IsGreatest (objective G h J '' feasible G) (objective G h J x) := by
    refine ⟨⟨_,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hm hy
  rw [pressure,hg.csSup_eq]
  exact hg

theorem ground_le (h : ℝ) (J : E → ℝ) : Cold.ground G J h ≤ pressure G h J := by
  rcases le_total 0 h with hp|hp
  · apply le_trans _ ((maximum G h J).2 ⟨_,extreme G 1 (Or.inr rfl),rfl⟩)
    norm_num [objective,entropy,binary,joint,ent,disagree,Cold.ground,abs_of_nonneg hp]
  apply le_trans _ ((maximum G h J).2 ⟨_,extreme G 0 (Or.inl rfl),rfl⟩)
  simp [objective,entropy,binary,joint,ent,disagree,Cold.ground,abs_of_nonpos hp]

end IsingGraphCovers.Bethe
