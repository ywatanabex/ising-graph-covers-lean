module
public import IsingGraphCovers.Paper04.ExactWindow

/-! Translating the scaled replica function to the all-tetrahedral median.
The normalizing constant is independent of the complex coordinate. -/
@[expose] public noncomputable section
namespace IsingGraphCovers.Tetrahedron
open Metric Ensemble Filter Set
open scoped Classical Topology
variable {J x : ℝ} {p q : ℕ → ℝ}

private theorem translate {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {d : ℕ → ℂ}
    (lim : TendstoLocallyUniformly F f atTop) (hf : Continuous f)
    (hd : Tendsto d atTop (𝓝 0)) :
    TendstoLocallyUniformly (fun n z => F n (d n + z)) f atTop := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε he z => ?_
  have h : 0 < ε/3 := by positivity
  obtain ⟨S,hs,u⟩ := Metric.tendstoLocallyUniformly_iff.mp lim _ h z
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hs (hf.continuousAt (ball_mem_nhds (f z) h)))
  refine ⟨ball z (r/2),ball_mem_nhds z (half_pos hr),?_⟩
  filter_upwards [u,hd.norm.eventually_lt_const (by simpa using half_pos hr :
    ‖(0:ℂ)‖ < r/2)] with n bound small w hw
  have a := mem_ball.mp hw
  have hw' := sub (mem_ball.mpr (a.trans (half_lt_self hr)))
  have ht := sub (mem_ball.mpr (show dist (d n + w) z < r by
    linarith [dist_triangle (d n+w) w z,dist_add_self_left w (d n)]))
  have l : dist (f w) (f z) < ε/3 := hw'.2
  have t : dist (f (d n+w)) (f z) < ε/3 := ht.2
  rw [dist_comm] at t
  have c := bound _ ht.1
  linarith [dist_triangle (f w) (f z) (f (d n+w)),
    dist_triangle (f w) (f (d n+w)) (F n (d n+w))]

private def displacement (p q : ℕ → ℝ) (n : ℕ) : ℂ := ↑(size n*(q n-p n))

private theorem shift (p q : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (q n:ℂ) + z/(size n:ℂ) = (p n:ℂ) + (displacement p q n + z)/((n+1:ℕ):ℂ) := by
  have e : (size n:ℂ) = ((n+1:ℕ):ℂ) := by simp [size]
  have ne : (size n:ℂ) ≠ 0 := by exact_mod_cast (size_pos n).ne'
  rw [← e,displacement,Complex.ofReal_mul,Complex.ofReal_sub,add_div,mul_div_cancel_left₀ _ ne]
  ring

private theorem move_center (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) :
    ∃ p : ℕ → ℝ, Tendsto (displacement p q) atTop (𝓝 0) ∧
      TendstoLocallyUniformly (fun n => (covers J n).scaledReplica (p n))
        (fun z => (Complex.exp (z*(P J+gain J*x:ℝ)) + Complex.exp (z*(P J+gain J:ℝ)))/2) atTop ∧
      TendstoLocallyUniformly (fun n => deriv ((covers J n).scaledReplica (p n)))
        (fun z => ((P J+gain J*x:ℝ) * Complex.exp (z*(P J+gain J*x:ℝ)) +
          (P J+gain J:ℝ) * Complex.exp (z*(P J+gain J:ℝ)))/2) atTop := by
  obtain ⟨θ,l,r⟩ := exists_between jump.peaks.lt
  have ht : θ ∈ Ioo (P J+gain J*x) (P J+gain J) := ⟨l,r⟩
  obtain ⟨p,hp⟩ := jump.peaks.centers ht
  refine ⟨p,?_,jump.peaks.replica_limit ht hp,jump.peaks.derivative_limit ht hp⟩
  unfold displacement
  simpa only [Complex.ofReal_zero] using (H.equivalent jump ht hp hq).ofReal

/-- The zeros are simple in the original order variable. -/
theorem Endpoint.local_zeros (H : Endpoint J) (jump : Jump J x) (hq : Exact J q) (k : ℤ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in atTop,
      (∃! w, w ∈ closedBall (Peaks.lattice (P J+gain J*x) (P J+gain J) k) r ∧
        (covers J n).replica (q n + w / (size n : ℂ)) = 0) ∧
      ∀ w ∈ closedBall (Peaks.lattice (P J+gain J*x) (P J+gain J) k) r,
        deriv (covers J n).replica (q n + w / (size n : ℂ)) ≠ 0 := by
  obtain ⟨p,hd,fn,dn⟩ := move_center H jump hq
  let z := Peaks.lattice (P J+gain J*x) (P J+gain J) k
  let F := fun n w => (covers J n).scaledReplica (p n) (displacement p q n + w)
  have hz : Complex.exp (z*(P J+gain J*x:ℝ)) + Complex.exp (z*(P J+gain J:ℝ)) = 0 :=
    (Rate.twoPoint_zero_iff jump.peaks.lt z).mpr ⟨k,rfl⟩
  have hm := (translate fn (by fun_prop) hd).tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  rw [hz,zero_div] at hm
  have e (n) : deriv (F n) = fun w =>
      deriv ((covers J n).scaledReplica (p n)) (displacement p q n + w) :=
    funext fun w => deriv_comp_const_add ..
  have der := translate dn (by fun_prop) hd
  have de : (fun n => deriv (F n)) = (fun n w =>
      deriv ((covers J n).scaledReplica (p n)) (displacement p q n + w)) := funext e
  rw [← de] at der
  obtain ⟨ρ,hρ,hr⟩ := stable_simple_zero (F := F) (z := z)
    (fun n w => (((covers J n).scaled_deriv (p n) (displacement p q n + w)).comp w
      ((hasDerivAt_id' w).const_add (displacement p q n))).differentiableAt)
    hm der (by fun_prop)
    (div_ne_zero (Rate.twoPoint_deriv_ne_zero jump.peaks.lt hz) (by norm_num))
  refine ⟨ρ,hρ,fun r hr' => ?_⟩
  filter_upwards [hr r hr'] with n hn
  simp_rw [shift p q n,replica_zeros]
  rw [e n] at hn
  exact ⟨hn.1,fun w hw => (covers J n).replica_simple_of_scaled (p n) _ (hn.2 w hw)⟩

theorem Endpoint.no_extra_zeros (H : Endpoint J) (jump : Jump J x) (hq : Exact J q)
    {K : Set ℂ} (hk : IsCompact K)
    (avoid : ∀ k : ℤ, Peaks.lattice (P J+gain J*x) (P J+gain J) k ∉ K) :
    ∀ᶠ n in atTop, ∀ z ∈ K, (covers J n).replica (q n + z/(size n : ℂ)) ≠ 0 := by
  obtain ⟨p,hd,fn,_⟩ := move_center H jump hq
  have free := eventually_zero_free (by fun_prop) (translate fn (by fun_prop) hd) hk
    (fun z hz => div_ne_zero (fun he => by
      obtain ⟨k,rfl⟩ := (Rate.twoPoint_zero_iff jump.peaks.lt z).mp he
      exact avoid k hz) (by norm_num))
  filter_upwards [free] with n hn z hz
  rw [shift p q n,Ne,replica_zeros]
  exact hn z hz

end IsingGraphCovers.Tetrahedron
