module

public import IsingGraphCovers.Common.Ising
public import Mathlib.Tactic

/-! The bipartite double cover and its labelled lifts.

`doubleCover G` is the two-sheeted cover `D(G)` in which every edge swaps the
sheets. It is bipartite (colour = sheet), so every cover of `D(G)` is
bipartite and `Graph.bipartite_gauge` turns the antiferromagnet on it into the
ferromagnet in the alternating field (`antiferro_gauge`).

`Z_iso` is the invariance of `Graph.Z` under isomorphisms that keep edge IDs
and orientations. `coverZ_compose` identifies an `M`-sheeted cover of `D(G)`
with a `2M`-sheeted cover of `G` whose sheet permutations exchange the two
halves `{0} × Fin M` and `{1} × Fin M`, with the same partition function.
The bijection is `wiringEquiv`. This fixes a particular division of the
sheets into two halves. Conditioning only on bipartiteness allows the
division to vary. -/

@[expose] public noncomputable section
namespace IsingGraphCovers.DoubleCover
open Real

variable {V E : Type}

/-- The bipartite double cover `D(G)`: every edge exchanges the two sheets. -/
def doubleCover (G : Graph V E) : Graph (V × Fin 2) (E × Fin 2) :=
  G.lift fun _ => Equiv.swap 0 1

theorem swap01_ne (i : Fin 2) : Equiv.swap (0 : Fin 2) 1 i ≠ i := by
  fin_cases i <;> decide

/-- Colour of a vertex of a cover of `D(G)`: its sheet in `D(G)`. -/
def colour {M : ℕ} (a : (V × Fin 2) × Fin M) : Bool := decide (a.1.2 = 0)

theorem colour_proper (G : Graph V E) {M : ℕ} (w : Wiring (E × Fin 2) M)
    (a : (E × Fin 2) × Fin M) :
    colour (((doubleCover G).lift w).src a) ≠ colour (((doubleCover G).lift w).dst a) := by
  obtain ⟨⟨e, i⟩, k⟩ := a
  simp only [colour, Graph.lift, doubleCover]
  fin_cases i <;> simp

/-- **Antiferromagnet on a cover of `D(G)` = ferromagnet in the alternating
field.** Arbitrary real couplings and fields on `D(G)`. -/
theorem antiferro_gauge [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E) {M : ℕ}
    (J : E × Fin 2 → ℝ) (h : V × Fin 2 → ℝ) (w : Wiring (E × Fin 2) M) :
    (doubleCover G).coverZ (fun e => -J e) h w =
      ((doubleCover G).lift w).Z (fun a => J a.1)
        (fun a => (if a.1.2 = 0 then -1 else 1) * h a.1) := by
  unfold Graph.coverZ
  rw [Graph.bipartite_gauge _ _ _ colour (colour_proper G w)]
  congr 1
  funext a
  simp [colour]

/-- Isomorphisms keeping edge IDs and orientations preserve `Z`. -/
theorem Z_iso {V₁ E₁ V₂ E₂ : Type} [Fintype V₁] [Fintype E₁] [DecidableEq V₁]
    [Fintype V₂] [Fintype E₂] [DecidableEq V₂] (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (φ : V₁ ≃ V₂) (ψ : E₁ ≃ E₂) (hs : ∀ e, G₂.src (ψ e) = φ (G₁.src e))
    (hd : ∀ e, G₂.dst (ψ e) = φ (G₁.dst e)) (J : E₂ → ℝ) (h : V₂ → ℝ) :
    G₂.Z J h = G₁.Z (J ∘ ψ) (h ∘ φ) := by
  unfold Graph.Z Graph.interaction
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr φ (Equiv.refl Bool))
  intro s
  congr 1
  apply congrArg₂ (· + ·)
  · rw [← Equiv.sum_comp ψ]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [hs, hd, Equiv.arrowCongr_apply]
  · rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Equiv.arrowCongr_apply]


/-! ### Covers of `D(G)` as half-exchanging covers of `G` -/

section Halves
variable {M : ℕ}

local notation "sw" => Equiv.swap (0 : Fin 2) 1

/-- Permutations of `Fin 2 × Fin M` that exchange the two halves. -/
def HalfSwap (M : ℕ) := {σ : Equiv.Perm (Fin 2 × Fin M) // ∀ x, (σ x).1 = sw x.1}

/-- The permutation `(s, i) ↦ (1 - s, p s i)`. -/
def pairPerm (p : Fin 2 → Equiv.Perm (Fin M)) : Equiv.Perm (Fin 2 × Fin M) where
  toFun x := (sw x.1, p x.1 x.2)
  invFun y := (sw y.1, (p (sw y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

theorem symm_fst (σ : HalfSwap M) (y : Fin 2 × Fin M) : (σ.1.symm y).1 = sw y.1 := by
  have := σ.2 (σ.1.symm y)
  rw [Equiv.apply_symm_apply] at this
  rw [this, Equiv.swap_apply_self]

/-- Sheet permutation of `D(G)`'s cover over the lifted edge `(e, s)`. -/
def component (σ : HalfSwap M) (s : Fin 2) : Equiv.Perm (Fin M) where
  toFun i := (σ.1 (s, i)).2
  invFun i := (σ.1.symm (sw s, i)).2
  left_inv i := by
    have e : σ.1 (s, i) = (sw s, (σ.1 (s, i)).2) := Prod.ext (σ.2 _) rfl
    simp only
    rw [← e, Equiv.symm_apply_apply]
  right_inv i := by
    have e : (s, (σ.1.symm (sw s, i)).2) = σ.1.symm (sw s, i) :=
      Prod.ext (by rw [symm_fst, Equiv.swap_apply_self]) rfl
    simp only
    rw [e, Equiv.apply_symm_apply]

/-- Pairs of permutations of `Fin M` are the half-exchanging permutations. -/
def halfSwapEquiv : (Fin 2 → Equiv.Perm (Fin M)) ≃ HalfSwap M where
  toFun p := ⟨pairPerm p, fun _ => rfl⟩
  invFun σ := component σ
  left_inv p := by funext s; ext i; rfl
  right_inv σ := Subtype.ext (Equiv.ext fun x => Prod.ext (σ.2 x).symm rfl)

theorem pairPerm_component (σ : HalfSwap M) : pairPerm (component σ) = σ.1 :=
  congrArg Subtype.val (halfSwapEquiv.right_inv σ)

/-- The `2M`-sheeted wiring of `G` obtained from an `M`-sheeted wiring of
`D(G)`, with sheets `Fin 2 × Fin M ≃ Fin (2 * M)`. -/
def compose (w : Wiring (E × Fin 2) M) : Wiring E (2 * M) :=
  fun e => (finProdFinEquiv).permCongr (pairPerm fun s => w (e, s))

/-- The composite wiring exchanges the two halves of the sheets. -/
def ExchangesHalves (w : Wiring E (2 * M)) : Prop :=
  ∀ e k, (finProdFinEquiv.symm (w e k)).1 = sw (finProdFinEquiv.symm k).1

theorem compose_exchanges (w : Wiring (E × Fin 2) M) : ExchangesHalves (compose w) := by
  intro e k
  simp [compose, Equiv.permCongr_apply, pairPerm]

/-- The sheet permutation over `e` of a half-exchanging wiring, read on
`Fin 2 × Fin M`. -/
def toHalf {w : Wiring E (2 * M)} (hw : ExchangesHalves w) (e : E) : HalfSwap M :=
  ⟨(finProdFinEquiv).symm.permCongr (w e), fun x => by
    have := hw e (finProdFinEquiv x)
    simpa [Equiv.permCongr_apply] using this⟩

/-- **Sample correspondence.** `M`-sheeted wirings of `D(G)`
are in bijection with the `2M`-sheeted wirings of `G` that exchange the two
fixed halves of the sheets. -/
def wiringEquiv : Wiring (E × Fin 2) M ≃ {w : Wiring E (2 * M) // ExchangesHalves w} where
  toFun w := ⟨compose w, compose_exchanges w⟩
  invFun w := fun a => component (toHalf w.2 a.1) a.2
  left_inv w := by
    funext a
    ext i
    simp [component, toHalf, compose, Equiv.permCongr_apply, pairPerm]
  right_inv w := by
    apply Subtype.ext
    funext e
    show (finProdFinEquiv).permCongr (pairPerm (component (toHalf w.2 e))) = w.1 e
    rw [pairPerm_component]
    ext k
    simp only [toHalf, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Relabel `(x, s, i) ↦ (x, (s, i))` with `Fin 2 × Fin M ≃ Fin (2 * M)`. -/
def flatten (X : Type) : (X × Fin 2) × Fin M ≃ X × Fin (2 * M) :=
  (Equiv.prodAssoc X (Fin 2) (Fin M)).trans (Equiv.prodCongr (Equiv.refl X) finProdFinEquiv)

/-- **Same partition function.** The cover of `D(G)` given by `w`
and the `2M`-sheeted cover `compose w` of `G` have the same `Z` for every
coupling and field pulled back from `G`. -/
theorem coverZ_compose [Fintype V] [Fintype E] [DecidableEq V] (G : Graph V E)
    (J : E → ℝ) (h : V → ℝ) (w : Wiring (E × Fin 2) M) :
    G.coverZ J h (compose w) = (doubleCover G).coverZ (fun a => J a.1) (fun a => h a.1) w := by
  unfold Graph.coverZ
  rw [Z_iso ((doubleCover G).lift w) (G.lift (compose w)) (flatten V) (flatten E)]
  · rfl
  · rintro ⟨⟨e, s⟩, i⟩; rfl
  · rintro ⟨⟨e, s⟩, i⟩
    have hx := finProdFinEquiv.symm_apply_apply (s, i)
    have h1 : (finProdFinEquiv (s, i)).divNat = s := congrArg Prod.fst hx
    have h2 : (finProdFinEquiv (s, i)).modNat = i := congrArg Prod.snd hx
    simp [flatten, Graph.lift, doubleCover, compose, Equiv.permCongr_apply, pairPerm, h1, h2]

end Halves

end IsingGraphCovers.DoubleCover
