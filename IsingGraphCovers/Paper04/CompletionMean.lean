module
public import IsingGraphCovers.Paper04.Ordering

/-! A connected cell as an expectation for one fixed placement with independent free matchings. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron.Diamond
open Real Ensemble Filter
open scoped Classical Topology

open Finset Orbits

open Faces
variable {m : ℕ} {d : E → ℕ}

def reward (J q : ℝ) (w : Wiring E m) :=
  exp (q * (base.gain (couplings J) 0 (P J) w - value J*count (profile w)))

def completionMean (J q : ℝ) (a : Placement m d) :=
  (∑ w ∈ population m d ∩ completions a, reward J q w) / (completions a).card

theorem same_sum (a b : Placement m d) (J q : ℝ) :
    (∑ w ∈ population m d ∩ completions a, reward J q w) =
    ∑ w ∈ population m d ∩ completions b, reward J q w := by
  choose g hg using fun v => Equiv.Perm.exists_extending_pair (a v) (b v)
    (a v).injective (b v).injective
  have eq (w : Wiring E m) : base.relabel w g ∈ population m d ∩ completions b ↔
      w ∈ population m d ∩ completions a := by
    simp only [mem_inter,population,mem_filter,mem_univ,true_and,relabel_profile,
      connected_relabel,realizes]
    have h (j : Index d) : (j.1,fun v => b v j) = labels g (j.1,fun v => a v j) :=
      Prod.ext rfl (funext fun v => (hg v j).symm)
    simp_rw [h,relabel_marks]
  have inj : Function.Injective (fun w : Wiring E m => base.relabel w g) := by
    intro w u e
    change base.relabel w g = base.relabel u g at e
    funext i
    apply Equiv.ext
    intro j
    apply (g (base.dst i)).injective
    rw [← Graph.relabel_step,e,Graph.relabel_step]
  refine sum_bij (fun w _ => base.relabel w g) (fun w hw => (eq w).mpr hw)
    (fun _ _ _ _ h => inj h) ?_ ?_
  · intro u hu
    obtain ⟨w,rfl⟩ := (Finite.injective_iff_surjective.mp inj) u
    exact ⟨w,(eq w).mp hu,rfl⟩
  intro w _
  simp only [reward,Graph.gain,Graph.coverZ_relabel,relabel_profile]

theorem placement_identity (hm : 1 < m) (hd : count d ≤ m) (a : Placement m d) (J q : ℝ) :
    (∑ w ∈ population m d, reward J q w) = multiplicity m d * completionMean J q a := by
  have db := count_twice hm d (reward J q)
  rw [sum_congr rfl (fun b _ => same_sum b a J q),sum_const,nsmul_eq_mul,
    card_univ,placements,Nat.cast_pow] at db
  have ratio : (m.descFactorial (count d):ℝ) = (m.factorial:ℝ)/(m-count d).factorial := by
    rw [eq_div_iff (by positivity),mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hd
  rw [ratio,div_pow] at db
  rw [completionMean,completion_count hd,multiplicity]
  simp only [prod_div_distrib,Nat.cast_prod]
  have h1 : (0:ℝ) < ∏ i, ((d i).factorial:ℝ) := by positivity
  have h2 : (0:ℝ) < ∏ i, ((m-count d+d i).factorial:ℝ) := by positivity
  apply mul_right_cancel₀ h1.ne'
  rw [db]
  field_simp

theorem ratio_identity (J q : ℝ) (n : ℕ) (hn : 1 ≤ n) (hd : count d ≤ n+1)
    (a : Placement (n+1) d) :
    ratio J n q d = (((n+1).factorial:ℝ)^6 / Fintype.card (Ω n)) * completionMean J q a := by
  let _inst := Surfaces.connected_states conn rank_ge n
  have h : (∑ w ∈ cell n d, exp (q*residue J n w)) =
      ∑ w ∈ population (n+1) d, reward J q w := by
    apply sum_bij (fun w _ => w.val)
    · intro w hw
      exact (mem_filter_univ _).mpr ⟨w.property,(mem_filter.mp hw).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro w hw
      obtain ⟨hc,he⟩ := (mem_filter.mp hw).2
      exact ⟨⟨w,hc⟩,(mem_filter_univ _).mpr he,rfl⟩
    exact fun _ _ => rfl
  simp only [ratio,Ensemble.prob_zero,← mul_sum,h,placement_identity (by omega) hd a,
    ← ticket_exact]
  rw [div_eq_iff (exp_pos _).ne']
  ring

theorem completion_zero (a : Placement m d) (J : ℝ) : completionMean J 0 a ≤ 1 := by
  simp only [completionMean,reward,zero_mul,exp_zero,sum_const,nsmul_eq_mul,mul_one]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_right) (by positivity)

end IsingGraphCovers.Tetrahedron.Diamond
