module
public import IsingGraphCovers.Paper02.FiniteTest

/-! Part II, Theorem C. The topological and local estimates are explicit
inputs. The comparison at Euler characteristic zero uses an additive error
independent of the degree of the cover. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Surfaces
open Real Set Filter Orbits
open scoped Classical Topology
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Graph V E} {J : E → ℝ} {h : V → ℝ} {p : ℝ}

/-- Form of the torus and Klein bottle estimates before absorbing defects.
D counts unclosed faces. The correction per defect is at most the loss. -/
def FlatComparison (G : Graph V E) (J : E → ℝ) (h : V → ℝ) (p : ℝ) : Prop :=
  ∃ a e c : ℝ, 0 < a ∧ 0 ≤ e ∧ e ≤ c ∧ (G.cycleRank-1)*e ≤ a ∧
    sigma G J h p ≤ (G.cycleRank-1)/a ∧
    ∀ m (w : Wiring E m), (G.lift w).support.Connected → ∃ D : ℕ,
      G.gain J h p w ≤ m*a-c*D+e*(D+1)

theorem flat_equal (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (L : LeadingLaw G J h p) (H : FlatComparison G J h p) :
    tau G J h p = sigma G J h p := by
  obtain ⟨a,e,c,ha,he,hec,hoe,hs,bd⟩ := H
  have line := (le_div_iff₀ ha).mp hs
  apply L.compare hc hr line (e := e)
  · apply le_of_mul_le_mul_right _ ha
    linarith [mul_le_mul_of_nonneg_right line he]
  intro m w hw
  obtain ⟨D,hD⟩ := bd m w hw
  linarith [mul_le_mul_of_nonneg_right hec (Nat.cast_nonneg (α := ℝ) D)]

/-- Number of faces minus (r−1), when the base is connected. -/
def euler (G : Graph V E) (T : ℕ) : ℤ := 1 - (G.cycleRank : ℤ) + T

omit [DecidableEq V] [DecidableEq E] in
theorem euler_eq (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank) (T : ℕ) :
    euler G T = (Fintype.card V : ℤ) - Fintype.card E + T := by
  unfold euler
  rw [cycleRank_of_connected G hc] at hr ⊢
  omega

/-- The high-temperature comparison for a common field. A positive Euler
characteristic uses a strict gap between the two short-cycle thresholds.
A negative one uses only the connected threshold and the base expansion.
At zero, neither argument suffices and the flat estimate enters. -/
theorem euler_criterion (hc : G.support.Connected) (hr : 2 ≤ G.cycleRank)
    (T : ℕ) (h : V → ℝ) (p A : ℝ → ℝ)
    (ha : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < A t)
    (law : ∀ᶠ t in 𝓝[>] (0:ℝ), LeadingLaw G (fun _ => t) h (p t))
    (positive : 0 < euler G T → ∃ x y : ℝ, x < y ∧
      Tendsto (fun t => A t * tau G (fun _ => t) h (p t)) (𝓝[>] 0) (𝓝 x) ∧
      Tendsto (fun t => A t * sigma G (fun _ => t) h (p t)) (𝓝[>] 0) (𝓝 y))
    (flat : euler G T = 0 → ∀ᶠ t in 𝓝[>] (0:ℝ), FlatComparison G (fun _ => t) h (p t))
    (higher : euler G T < 0 →
      Tendsto (fun t => A t * sigma G (fun _ => t) h (p t)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => G.excess (fun _ => t) h (p t) / A t) (𝓝[>] 0) (𝓝 (T:ℝ)) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ m (w : Wiring E m), (G.lift w).support.Connected →
        G.gain (fun _ => t) h (p t) w ≤ m*G.excess (fun _ => t) h (p t)) :
    ∃ j > (0:ℝ), ∀ t ∈ Ioc (0:ℝ) j,
      tau G (fun _ => t) h (p t) < sigma G (fun _ => t) h (p t) ↔ 0 < euler G T := by
  suffices hfin : ∀ᶠ t in 𝓝[>] (0:ℝ), tau G (fun _ => t) h (p t) < sigma G (fun _ => t) h (p t)
    ↔ 0 < euler G T by
    obtain ⟨j,hj,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hfin
    exact ⟨j,hj,fun _ ht => sub ht⟩
  rcases lt_trichotomy (euler G T) 0 with neg|zero|pos
  · obtain ⟨h1,h2,b⟩ := higher neg
    have gap : 1*(T:ℝ) < G.cycleRank-1 := by
      unfold euler at neg
      rw [one_mul,lt_sub_iff_add_lt]
      exact_mod_cast (by omega : T+1 < G.cycleRank)
    filter_upwards [ha,law,b,(h1.mul h2).eventually_lt_const gap] with t ht L bound H
    have line : sigma G (fun _ => t) h (p t) * G.excess (fun _ => t) h (p t) ≤
        G.cycleRank-1 := by
      refine le_trans ?_ H.le
      exact le_of_eq (by field_simp)
    have eq := L.compare hc hr line (e := 0) (by simp) (by simpa using bound)
    exact iff_of_false (not_lt_of_ge eq.ge) (not_lt_of_ge neg.le)
  · filter_upwards [law,flat zero] with t L H
    exact iff_of_false (not_lt_of_ge (flat_equal hc hr L H).ge) (not_lt_of_ge zero.le)
  obtain ⟨x,y,hxy,hx,hy⟩ := positive pos
  filter_upwards [ha,hx.eventually_lt hy hxy] with t ht H
  exact iff_of_true ((mul_lt_mul_iff_right₀ ht).mp H) pos

end IsingGraphCovers.Surfaces
