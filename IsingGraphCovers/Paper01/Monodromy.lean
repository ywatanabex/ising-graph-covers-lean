module

public import IsingGraphCovers.Paper01.CycleLift
public import Mathlib.Tactic

/-! Paper I, §1.1: the cycles of a cover of a single cycle and the monodromy.

For a wiring `w` of the cycle with `n + 2` vertices (`CycleLift.cycle n`),
`transport w k` is the transport along the first `k` edges
`w (k-1) ⋯ w 1 w 0`, and `monodromy w = transport w (n + 2)` is the permutation of
the sheets over the vertex `0` obtained by going once around the base cycle.

`orbit_zero_iff`: `(0, i)` lies on the cycle of the cover through `(0, j)` iff
`i` and `j` lie in the same cycle of the monodromy.

`sheets_eq_cycleLen`: every cycle `O` of the cover passes over vertex `0`, and
for any `(0, j) ∈ O` the number `ℓ(O)` of sheets of `O` over the base edge `0`
equals the length of the monodromy cycle through `j` (fixed points have length
one). So `O` has `(n + 2) ℓ(O)` edges (`CycleLift.coverZ_cycle`).

`coverZ_monodromy`: with `t = ∏_e tanh J_e`,
`Z_H = (2^{n+2} ∏_e cosh J_e)^M ∏_{c} (1 + t^{|c|})`, the product over the
cycles `c` of the monodromy (including fixed points), i.e. `Z_H` depends on the
wiring only through the cycle type of the monodromy (`coverZ_cycleType`). -/

@[expose] public noncomputable section
namespace IsingGraphCovers.Monodromy
open Real Finset CycleLift

variable {n M : ℕ}

/-- The vertex reached after `k` steps from `0`. -/
def pos (k : ℕ) : Fin (n + 2) := ⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem pos_succ (k : ℕ) : (pos (k + 1) : Fin (n + 2)) = pos k + 1 := by
  ext
  simp only [pos, Fin.val_add, Fin.val_one]
  rw [Nat.add_mod (k % (n + 2)), Nat.mod_mod, ← Nat.add_mod]

/-- Transport along the first `k` edges of the base cycle, starting at vertex `0`. -/
def transport (w : Wiring (Fin (n + 2)) M) : ℕ → Equiv.Perm (Fin M)
  | 0 => 1
  | k + 1 => w (pos k) * transport w k

/-- The monodromy: once around the base cycle, starting and ending at vertex `0`. -/
def monodromy (w : Wiring (Fin (n + 2)) M) : Equiv.Perm (Fin M) := transport w (n + 2)

/-- Length of the cycle of `μ` through `j` (a fixed point has length one). -/
def cycleLen (μ : Equiv.Perm (Fin M)) (j : Fin M) : ℕ := #{i | μ.SameCycle j i}

theorem next_pow_zero (w : Wiring (Fin (n + 2)) M) (k : ℕ) (j : Fin M) :
    (next w ^ k) (0, j) = (pos k, transport w k j) := by
  induction k with
  | zero => ext <;> simp [transport, pos]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pos_succ]
    simp [next, transport]

theorem next_pow_period (w : Wiring (Fin (n + 2)) M) (j : Fin M) :
    (next w ^ (n + 2)) (0, j) = (0, monodromy w j) := by
  rw [next_pow_zero]
  ext <;> simp [monodromy, pos]

theorem next_pow_period_mul (w : Wiring (Fin (n + 2)) M) (q : ℕ) (j : Fin M) :
    (next w ^ ((n + 2) * q)) (0, j) = (0, (monodromy w ^ q) j) := by
  induction q generalizing j with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, next_pow_period, ih,
      pow_succ, Equiv.Perm.mul_apply]

/-- **Cycles of the cover over vertex `0` are the cycles of the monodromy.** -/
theorem orbit_zero_iff (w : Wiring (Fin (n + 2)) M) (i j : Fin M) :
    (next w).SameCycle (0, j) (0, i) ↔ (monodromy w).SameCycle j i := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
    have ht' : (next w ^ (t % (n + 2))) ((next w ^ ((n + 2) * (t / (n + 2)))) (0, j)) =
        (0, i) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.mod_add_div]; exact ht
    rw [next_pow_period_mul, next_pow_zero] at ht'
    have hr : t % (n + 2) = 0 := by
      have h1 := congrArg (fun a => (a.1 : ℕ)) ht'
      simp only [pos, Fin.val_zero] at h1
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at h1
    rw [hr] at ht'
    simp only [transport, Equiv.Perm.coe_one, id_eq, Prod.mk.injEq] at ht'
    exact ⟨((t / (n + 2) : ℕ) : ℤ), by rw [zpow_natCast]; exact ht'.2⟩
  · intro h
    obtain ⟨q, hq⟩ := h.exists_nat_pow_eq
    exact ⟨((n + 2) * q : ℕ), by rw [zpow_natCast, next_pow_period_mul, hq]⟩

/-- Every cycle of the cover passes over vertex `0`. -/
theorem exists_zero_mem {w : Wiring (Fin (n + 2)) M} {O : Finset (Fin (n + 2) × Fin M)}
    (hO : O ∈ orbits (next w)) : ∃ j, (0, j) ∈ O := by
  obtain ⟨x, -, rfl⟩ := mem_image.mp hO
  have hpos : 0 < sheets (orb (next w) x) := by
    have hc := card_eq (orbit_invariant hO)
    have : 0 < #(orb (next w) x) := card_pos.mpr ⟨x, self_mem_orb x⟩
    rw [hc] at this
    exact Nat.pos_of_mul_pos_left this
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  rw [mem_filter] at ha
  exact ⟨a.2, by rw [← ha.2]; exact ha.1⟩

/-- **`ℓ(O)` is the length of a monodromy cycle.** -/
theorem sheets_eq_cycleLen {w : Wiring (Fin (n + 2)) M} {O : Finset (Fin (n + 2) × Fin M)}
    (hO : O ∈ orbits (next w)) {j : Fin M} (hj : (0, j) ∈ O) :
    sheets O = cycleLen (monodromy w) j := by
  obtain ⟨x, -, rfl⟩ := mem_image.mp hO
  rw [orb_eq (mem_orb.mp hj)]
  unfold sheets cycleLen
  refine card_nbij' Prod.snd (fun i => ((0 : Fin (n + 2)), i)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_orb] at ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    obtain ⟨h1, h2⟩ := ha
    have : a = (0, a.2) := Prod.ext h2 rfl
    rw [this] at h1
    exact (orbit_zero_iff w _ _).mp h1
  · intro i hi
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
    simp only [coe_filter, Set.mem_ofPred_eq, mem_orb]
    exact ⟨(orbit_zero_iff w _ _).mpr hi, trivial⟩
  · intro a ha
    simp only [coe_filter, Set.mem_ofPred_eq] at ha
    exact Prod.ext ha.2.symm rfl
  · intro i _; rfl

/-- Restriction of a set of lifted edges to the sheets over vertex `0`. -/
def overZero (O : Finset (Fin (n + 2) × Fin M)) : Finset (Fin M) :=
  (O.filter fun a => a.1 = 0).image Prod.snd

theorem mem_overZero {O : Finset (Fin (n + 2) × Fin M)} {i : Fin M} :
    i ∈ overZero O ↔ (0, i) ∈ O := by
  simp only [overZero, mem_image, mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, h0⟩, rfl⟩
    rwa [← h0]
  · intro h; exact ⟨(0, i), ⟨h, rfl⟩, rfl⟩

theorem overZero_orb (w : Wiring (Fin (n + 2)) M) (j : Fin M) :
    overZero (orb (next w) (0, j)) = orb (monodromy w) j := by
  ext i
  rw [mem_overZero, mem_orb, mem_orb, orbit_zero_iff]

/-- **Paper I, §1.1, monodromy form.** For any `M`-sheeted cover of the cycle
with `n + 2` vertices at zero field, with `t = ∏_e tanh J_e`,
`Z_H = (2^{n+2} ∏_e cosh J_e)^M ∏_{c} (1 + t^{|c|})`, the product running over
the cycles `c` of the monodromy permutation (fixed points included). -/
theorem coverZ_monodromy (J : Fin (n + 2) → ℝ) (w : Wiring (Fin (n + 2)) M) :
    (cycle n).coverZ J 0 w = (2 ^ (n + 2) * ∏ e, cosh (J e)) ^ M *
      ∏ c ∈ orbits (monodromy w), (1 + (∏ e, tanh (J e)) ^ #c) := by
  rw [(coverZ_cycle J w).1]
  congr 1
  refine Finset.prod_bij (fun O _ => overZero O) ?_ ?_ ?_ ?_
  · intro O hO
    obtain ⟨j, hj⟩ := exists_zero_mem hO
    obtain ⟨x, -, rfl⟩ := mem_image.mp hO
    rw [orb_eq (mem_orb.mp hj), overZero_orb]
    exact mem_image_of_mem _ (mem_univ _)
  · intro O hO O' hO' he
    obtain ⟨j, hj⟩ := exists_zero_mem hO
    have hj' : (0, j) ∈ O' := mem_overZero.mp (he ▸ mem_overZero.mpr hj)
    obtain ⟨x, -, rfl⟩ := mem_image.mp hO
    obtain ⟨y, -, rfl⟩ := mem_image.mp hO'
    rw [orb_eq (mem_orb.mp hj), orb_eq (mem_orb.mp hj')]
  · intro c hc
    obtain ⟨j, -, rfl⟩ := mem_image.mp hc
    exact ⟨orb (next w) (0, j), mem_image_of_mem _ (mem_univ _), overZero_orb w j⟩
  · intro O hO
    obtain ⟨j, hj⟩ := exists_zero_mem hO
    have hs := sheets_eq_cycleLen hO hj
    obtain ⟨x, -, rfl⟩ := mem_image.mp hO
    rw [orb_eq (mem_orb.mp hj)] at hs ⊢
    rw [overZero_orb, hs]
    rfl

/-- The cycle type of the monodromy with fixed points included: the multiset of
the lengths of its cycles. Its sum is `M`. -/
def fullCycleType (μ : Equiv.Perm (Fin M)) : Multiset ℕ :=
  (orbits μ).val.map Finset.card

/-- **`Z_H` through the cycle type of the monodromy.** -/
theorem coverZ_cycleType (J : Fin (n + 2) → ℝ) (w : Wiring (Fin (n + 2)) M) :
    (cycle n).coverZ J 0 w = (2 ^ (n + 2) * ∏ e, cosh (J e)) ^ M *
      ((fullCycleType (monodromy w)).map fun ℓ => 1 + (∏ e, tanh (J e)) ^ ℓ).prod := by
  rw [coverZ_monodromy, fullCycleType, Multiset.map_map]
  rfl

theorem fullCycleType_sum (μ : Equiv.Perm (Fin M)) : (fullCycleType μ).sum = M := by
  have h := Finset.card_biUnion (s := orbits μ) (t := id)
    (fun O hO O' hO' hne => orbits_pairwiseDisjoint hO hO' hne)
  have hU : (orbits μ).biUnion id = univ := by
    ext x
    simp only [mem_biUnion, id, mem_univ, iff_true]
    exact ⟨orb μ x, mem_image_of_mem _ (mem_univ _), self_mem_orb x⟩
  rw [hU, card_univ, Fintype.card_fin] at h
  exact h.symm

end IsingGraphCovers.Monodromy
