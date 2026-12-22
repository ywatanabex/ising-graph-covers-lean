module
public import IsingGraphCovers.Paper02.Triangles
public import IsingGraphCovers.Paper01.PressureRange

/-! The all-cover assertions for the diamond in Theorem A(b).
The only parameter is J. No counting, Bethe or variational hypothesis. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Triangles
open Circuit Orbits Ensemble Filter Real Set
open scoped Topology
variable {J : ℝ}

abbrev dP (J : ℝ) := Bethe.pressure diamond 0 (fun _ => J)

def DiamondLaw (J : ℝ) : Prop :=
  let a := delta J
  let p := dP J
  let critical := 2/a
  tau diamond (fun _ => J) 0 p = critical ∧
  critical < sigma diamond (fun _ => J) 0 p ∧
  (∀ u ≥ (0:ℝ), Tendsto (diamond.leading (fun _ => J) 0 p u) atTop
    (𝓝 (max 0 (u*a-2)))) ∧
  ∃ x ∈ Ioo (0:ℝ) (1/2), log x = 2*(x-1) ∧
    CoexistenceWindow (fun n => diamond.allCovers (fun _ => J) 0 (n+1))
      (fun n => critical*log (size n) + log (x*(1-x))/a) (p+a*x) (p+a)

theorem diamond_at (h : Small (Fin 5) 3 J) : DiamondLaw J := by
  have hr := dRank.ge
  have W := (dCut h).wiringLaw dConn hr (Bethe.warm_gain _ h.pos.le h.bethe)
  have L : LeadingLaw diamond (fun _ => J) 0 (dP J) :=
    leading_warm dConn hr h.pos.le h.half (fun _ => h.pos) (fun _ => le_rfl)
      (by simpa using h.bethe)
  have law := two_lines dConn hr (dCut h).residual W L
  unfold TwoLines at law
  dsimp only [dP] at law
  rw [dRank,dExcess h,Nat.cast_ofNat] at law
  refine ⟨law.1,law.2.1,fun u hu => (law.2.2 u hu).1,?_⟩
  obtain ⟨x,⟨hx,he⟩,_⟩ := Phase.coexistence_root (by norm_num : (1:ℝ)<2)
  refine ⟨x,hx,he,?_⟩
  have hx' : x < 1 := by linarith [hx.2]
  have P := W.toCount
  rw [dRank,Nat.cast_ofNat,dExcess h] at P
  have H := (P.peaks (by norm_num) hx he).window_law
  have eq : tilt 2 (delta J) (Count.critical 2 x) =
      fun n => 2/delta J*log (size n) + log (x*(1-x))/delta J := by
    funext n
    rw [tilt,Count.critical,log_mul hx.1.ne' (sub_pos.mpr hx').ne']
    ring
  rw [eq] at H
  exact H

theorem diamond_all : ∃ j > (0:ℝ), ∀ J ∈ Ioc (0:ℝ) j, DiamondLaw J := by
  obtain ⟨j,hj,h⟩ := small_interval (Fin 5) 3
  exact ⟨j,hj,fun _ hJ => diamond_at (h _ hJ)⟩

end IsingGraphCovers.Triangles
