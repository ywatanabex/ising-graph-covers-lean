module
public import IsingGraphCovers.Paper01.LiftProjection
public import IsingGraphCovers.Paper01.UniformResidual
public import IsingGraphCovers.Paper01.FieldTemperature

/-! Balance on the base, propagation in the tree gauges of a section-free lift.
A shortest circuit fundamental for T has just one chord. It determines that
chord uniquely, and its detour along T preserves the sheet label. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Circuit
open Real Filter Set
open scoped Topology Classical

open Hidden CycleLift Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {m g : ℕ} {w : Wiring E m}

def off (T : Finset E) (C : Inputs E m) := C.filter fun a => a.1 ∉ T

def Forest (G : Graph V E) (T : Finset E) :=
  ∀ A ⊆ T, A.Nonempty → ∃ e ∈ A, Leaf G A e (G.src e) ∨ Leaf G A e (G.dst e)

variable [Fintype E]

def fund (G : Graph V E) (w : Wiring E m) (g : ℕ) (T : Finset E) :=
  (shortest (G.lift w) g).filter fun C => (off T C).card = 1

def chords (G : Graph V E) (w : Wiring E m) (g : ℕ) (T : Finset E) :=
  (fund G w g T).biUnion (off T)

theorem chords_card {T : Finset E} (ht : Forest G T) :
    (chords G w g T).card = (fund G w g T).card := by
  have each (C) (hc : C ∈ fund G w g T) := (mem_filter.mp hc).2
  unfold chords
  rw [card_biUnion]
  · simp [sum_congr (s₁ := fund G w g T) rfl each]
  intro A ha B hb hn
  rw [Function.onFun,Finset.disjoint_left]
  intro b ba bb
  have one (C) (h : C ∈ fund G w g T) (hc : b ∈ off T C) : off T C = {b} :=
    (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
      (by rw [each C h,Finset.card_singleton])).symm
  have ev (C) (h : C ∈ fund G w g T) :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.2.1
  exact hn (unique_chord T ht (ev A ha) (ev B hb) ((one A ha ba).trans (one B hb bb).symm))

def same (G : Graph V E) (w : Wiring E m) (l : V → Equiv.Perm (Fin m)) :=
  univ.filter (fun a : E × Fin m => l (G.src a.1) a.2 = l (G.dst a.1) (w a.1 a.2))

omit [DecidableEq V] in
theorem along {x y : V × Fin m} {l : V → Equiv.Perm (Fin m)}
    (p : Route G w (same G w l)ᶜ g x y) : l x.1 x.2 = l y.1 y.2 := by
  induction p with
  | stay => rfl
  | fwd h _ ih => exact (mem_filter.mp (notMem_compl.mp h)).2.trans ih
  | bwd h _ ih => exact (mem_filter.mp (notMem_compl.mp h)).2.symm.trans ih

theorem routes {T : Finset E} {l : V → Equiv.Perm (Fin m)}
    (eq : ∀ e ∈ T, ∀ i, l (G.src e) i = l (G.dst e) (w e i)) :
    chords G w g T ⊆ same G w l ∧
      ∀ b ∈ chords G w g T, Route G w (chords G w g T ∪ (same G w l)ᶜ) g
        (G.src b.1,b.2) (G.dst b.1,w b.1 b.2) := by
  have aux (b) (hb : b ∈ chords G w g T) (F : Inputs E m)
      (hf : ∀ a ∈ F, a.1 ∉ T) :
      Route G w F g (G.src b.1,b.2) (G.dst b.1,w b.1 b.2) := by
    obtain ⟨C,hc,hb⟩ := mem_biUnion.mp hb
    obtain ⟨h,one⟩ := mem_filter.mp hc
    obtain ⟨h,s⟩ := mem_filter.mp h
    refine (detours (mem_filter.mp h).2 s.le).2 b (mem_filter.mp hb).1 F ?_
    intro a ha he
    exact Finset.card_le_one.mp one.le a (show a ∈ off T C from mem_filter.mpr ⟨he,hf a ha⟩) b hb
  have outside (a) (ha : a ∈ (same G w l)ᶜ) : a.1 ∉ T :=
    fun ht => mem_compl.mp ha (mem_filter.mpr ⟨Finset.mem_univ _,eq _ ht _⟩)
  refine ⟨fun b hb => mem_filter.mpr ⟨Finset.mem_univ _,along (aux b hb _ outside)⟩,?_⟩
  intro b hb
  refine aux b hb _ ?_
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨C,_,hc⟩ := mem_biUnion.mp ha
    exact (mem_filter.mp hc).2
  exact outside a ha

theorem average (hg : ForestBelow G g) {S : Finset (Finset E)} {a : Finset E → ℝ}
    {p : ℝ} (hf : ∀ T ∈ S, Forest G T)
    (ha : ∀ C ∈ shortest G g, (∑ T ∈ S, if (C \ T).card = 1 then a T else 0) = p) :
    (∑ T ∈ S, a T * (chords G w g T).card) = p * (shortest (G.lift w) g).card := by
  let B := shortest (G.lift w) g
  calc
    _ = ∑ T ∈ S, ∑ C ∈ B, if (off T C).card = 1 then a T else 0 := by
      refine sum_congr rfl fun T hT => ?_
      rw [chords_card (hf T hT),fund,Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      refine sum_congr rfl fun C _ => ?_
      split <;> simp
    _ = _ := by
      rw [sum_comm]
      have each (C : Inputs E m) (h : C ∈ B) :
          (∑ T ∈ S, if (off T C).card = 1 then a T else 0) = p := by
        obtain ⟨hc,inj⟩ := projected hg h
        rw [← ha _ hc]
        refine sum_congr rfl fun T _ => ?_
        have e : (C.image Prod.fst \ T).card = (off T C).card := by
          rw [show C.image Prod.fst \ T =
              (C.image Prod.fst).filter (fun e => e ∉ T) by ext; simp,filter_image]
          exact card_image_of_injOn (inj.mono (fun _ h => (mem_filter.mp h).1))
        rw [e]
      rw [sum_congr rfl each,sum_const,nsmul_eq_mul,mul_comm]

variable [Fintype V]

/-- The base weights and the propagation inequality in tree coordinates.
Only acyclicity of the trees, the probability of each shortest circuit
having a single chord and propagation on section-free lifts are needed. -/
def TreeBalance (G : Graph V E) (g : ℕ) : Prop :=
  ForestBelow G g ∧ 1 ≤ g ∧ 0 < (shortest G g).card ∧
  ∃ (η : ℝ) (S : Finset (Finset E)) (a : Finset E → ℝ), 0 < η ∧
    (∑ T ∈ S, a T) = 1 ∧ (∀ T ∈ S, 0 ≤ a T) ∧ (∀ T ∈ S, Forest G T) ∧
    (∀ C ∈ shortest G g, (∑ T ∈ S, if (C \ T).card = 1 then a T else 0) =
       G.cycleRank / ((shortest G g).card:ℝ)) ∧
    ∀ (m : ℕ) (w : Wiring E m), ¬ G.HasSheet w →
      ∃ l : Finset E → V → Equiv.Perm (Fin m),
        (∀ T ∈ S, ∀ e ∈ T, ∀ i, l T (G.src e) i = l T (G.dst e) (w e i)) ∧
        η * (shortest (G.lift w) g).card ≤ ∑ T ∈ S, a T *
          ((shortest (G.lift w) g).filter fun C => ¬C ⊆ same G w (l T)).card

theorem TreeBalance.lift (H : TreeBalance G g) : G.CycleBalance g := by
  obtain ⟨hg,hg',pos,η,S,a,hη,total,nn,hf,ha,hp⟩ := H
  refine ⟨hg',pos,η,overlap E g,hη,?_,?_⟩
  · unfold overlap
    positivity
  intro m w hn
  obtain ⟨l,eq,bad⟩ := hp m w hn
  refine ⟨fun C h => hg.lift w (mem_filter.mp h).2,?_,fun _ h => overlap_le w h,
    Finset E,S,a,chords G w g,fun T => same G w (l T),total,nn,fun T h => routes (eq T h),
    average hg hf ha,bad⟩
  intro C h
  obtain ⟨h,e⟩ := mem_filter.mp h
  exact detours (mem_filter.mp h).2 e.le

/-- High-temperature part of Proposition 3.3 at h = 0. -/
theorem TreeBalance.residual (H : TreeBalance G g) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.ResidualEstimate (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) :=
  Bethe.high_residual G H.lift

theorem TreeBalance.high_interval (H : TreeBalance G g)
    (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.UniformResidual (fun _ => J) 0 (Bethe.pressure G 0 (fun _ => J)) :=
  Bethe.high_interval G hc hr H.lift

theorem TreeBalance.field (H : TreeBalance G g) {h : ℝ} (bounds : Bethe.PolymerBounds G g h) :
    ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j,
      G.ResidualEstimate (fun _ => J) (fun _ => h) (Bethe.pressure G h (fun _ => J)) :=
  bounds.residual H.lift

end IsingGraphCovers.Circuit
