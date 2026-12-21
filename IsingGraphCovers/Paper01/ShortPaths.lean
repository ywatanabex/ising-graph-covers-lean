module
public import IsingGraphCovers.Paper01.HiddenInputs

/-! Short paths in the exposed part of a labelled lift determine hidden outputs. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Hidden
open Real Filter Set
open scoped Topology Classical

variable {V E : Type} {m : ℕ} (G : Graph V E) (w : Wiring E m)
    (S : Inputs E m)

/-- A walk of at most R steps using none of the deleted edge lifts.
Both orientations are allowed. -/
inductive Route : ℕ → V × Fin m → V × Fin m → Prop
  | stay {R x} : Route R x x
  | fwd {R x e i} (h : (e,i) ∉ S)
      (p : Route R (G.dst e,w e i) x) : Route (R+1) (G.src e,i) x
  | bwd {R x e i} (h : (e,i) ∉ S)
      (p : Route R (G.src e,i) x) : Route (R+1) (G.dst e,w e i) x

abbrev Code (E : Type) (R : ℕ) := Fin R → Option (E × Bool)

def read (u : Wiring E m) : (R : ℕ) → Fin m → Code E R → Fin m
  | 0, i, _ => i
  | r+1, i, c =>
    let j := match c 0 with
      | none => i
      | some (d,true) => u d i
      | some (d,false) => (u d).symm i
    read u r j (Fin.tail c)

def reader (R : ℕ) : Reader E m (Code E R) :=
  fun u a => read u R a.2

variable {G w S} {R : ℕ} {x y : V × Fin m}

theorem Route.code (p : Route G w S R x y) :
    ∃ c : Code E R, ∀ u, Agree S w u → read u R x.2 c = y.2 := by
  induction p with
  | @stay r x =>
    refine ⟨fun _ => none, fun u _ => ?_⟩
    induction r with
    | zero => rfl
    | succ r ih => exact ih
  | @fwd r x e i hi _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨Fin.cons (some (e,true)) c,fun u hu => ?_⟩
    simpa [read,hu e i hi] using hc u hu
  | @bwd r x e i hi _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨Fin.cons (some (e,false)) c,fun u hu => ?_⟩
    simpa [read,← hu e i hi] using hc u hu

theorem Route.mono {r : ℕ} (p : Route G w S R x y) (h : R ≤ r) :
    Route G w S r x y := by
  induction p generalizing r with
  | stay => exact .stay
  | fwd hi _ ih =>
    cases r with
    | zero => omega
    | succ r => exact .fwd hi (ih (by omega))
  | bwd hi _ ih =>
    cases r with
    | zero => omega
    | succ r => exact .bwd hi (ih (by omega))

theorem Route.weaken {A : Inputs E m} (p : Route G w S R x y) (h : A ⊆ S) :
    Route G w A R x y := by
  induction p with
  | stay => exact .stay
  | fwd hi _ ih => exact .fwd (fun hx => hi (h hx)) ih
  | bwd hi _ ih => exact .bwd (fun hx => hi (h hx)) ih

def Short (G : Graph V E) (w : Wiring E m) (R : ℕ) (S : Inputs E m) :=
  ∀ a ∈ S, Route G w S R (G.src a.1,a.2) (G.dst a.1,w a.1 a.2)

theorem Short.reads (p : Short G w R S) : Reads (reader R) S w := by
  choose c hc using fun a : S => (p _ a.property).code
  exact ⟨c,fun u hu a => hc a u hu⟩

variable [Fintype E]

def capacity (G : Graph V E) (w : Wiring E m) (R : ℕ) :=
  (Finset.univ.filter (Short G w R)).sup Finset.card

theorem Short.le (p : Short G w R S) : S.card ≤ capacity G w R :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩)

theorem attained (G : Graph V E) (w : Wiring E m) (R : ℕ) :
    ∃ S, Short G w R S ∧ S.card = capacity G w R := by
  have h : (Finset.univ.filter (Short G w R)).Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Short]⟩⟩
  obtain ⟨S,hS,e⟩ := Finset.exists_mem_eq_sup _ h Finset.card
  exact ⟨S,(Finset.mem_filter.mp hS).2,e.symm⟩

theorem capacity_mono {r : ℕ} (h : R ≤ r) :
    capacity G w R ≤ capacity G w r := by
  obtain ⟨A,p,e⟩ := attained G w R
  rw [← e]
  exact Short.le (fun a ha => (p a ha).mono h : Short G w r A)

/-- Every edge of a cycle has a detour in the other edges. This formulation
also allows any family of edge sets with such detours. -/
def Detours (G : Graph V E) (w : Wiring E m) (R : ℕ) (C : Inputs E m) :=
  C.Nonempty ∧ ∀ a ∈ C, ∀ A : Inputs E m, (∀ b ∈ A, b ∈ C → b = a) →
    Route G w A R (G.src a.1,a.2) (G.dst a.1,w a.1 a.2)

def Hits (S : Inputs E m) (cycles : Finset (Inputs E m)) :=
  ∀ C ∈ cycles, ∃ a ∈ C, a ∈ S

theorem cut_short (cycles : Finset (Inputs E m))
    (hd : ∀ C ∈ cycles, Detours G w R C) :
    ∃ A, Hits A cycles ∧ Short G w R A ∧ ∀ a ∈ A, ∃ C ∈ cycles, a ∈ C := by
  have ne : (Finset.univ.filter (fun A => Hits A cycles)).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC => ?_⟩⟩
    obtain ⟨a,ha⟩ := (hd C hC).1
    exact ⟨a,ha,Finset.mem_univ _⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image _ Finset.card ne
  have hit := (Finset.mem_filter.mp hA).2
  suffices ∀ a ∈ A, ∃ C ∈ cycles, a ∈ C ∧ ∀ b ∈ A, b ∈ C → b = a by
    refine ⟨A,hit,?_,?_⟩
    · intro a ha
      obtain ⟨C,hC,hi,hu⟩ := this a ha
      exact (hd C hC).2 a hi A hu
    intro a ha
    obtain ⟨C,hC,hi,_⟩ := this a ha
    exact ⟨C,hC,hi⟩
  intro a ha
  have bad : ¬Hits (A.erase a) cycles := fun h =>
    (Finset.card_lt_card (Finset.erase_ssubset ha)).not_ge
      (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  unfold Hits at bad
  push Not at bad
  obtain ⟨C,hC,h⟩ := bad
  have uniq : ∀ b ∈ A, b ∈ C → b = a := fun b hb hC' => by
    by_contra hne
    exact h b hC' (Finset.mem_erase.mpr ⟨hne,hb⟩)
  obtain ⟨b,hb,hb'⟩ := hit C hC
  exact ⟨C,hC,uniq _ hb' hb ▸ hb,uniq⟩

theorem cut_bound (cycles : Finset (Inputs E m))
    (hd : ∀ C ∈ cycles, Detours G w R C) :
    ∃ A, Hits A cycles ∧ A.card ≤ capacity G w R := by
  obtain ⟨A,hit,short,_⟩ := cut_short cycles hd
  exact ⟨A,hit,short.le⟩

end IsingGraphCovers.Hidden
