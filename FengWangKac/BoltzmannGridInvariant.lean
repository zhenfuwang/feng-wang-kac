import FengWangKac.BoltzmannInvariantCollision

/-! # Exact conservation at every Euler step and in the time-dependent limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

variable {φ : Velocity → ℝ}

theorem SupBound.dressed_integrable (hh : SupBound h L)
    (hi : Integrable (fun v => φ v * thermal a 0 v)) :
    Integrable (fun v => φ v * dressed a h v) := by
  simp only [dressed,← mul_assoc,mul_comm _ (h _)]
  simpa only [← mul_assoc] using hi.bdd_mul hh.continuous.aestronglyMeasurable
    ⟨L,fun v => (Real.norm_eq_abs _).trans_le (hh.bound v)⟩

namespace LocalData

variable (D : LocalData b γ a f)

theorem grid_invariant (hε : ε ∈ Ioc (0:ℝ) 1) (ht : n*D.stepSize ε ≤ D.T)
    (hφ : CollisionInvariant φ) (hm : Measurable φ)
    (hi : Integrable (fun v => φ v * thermal a 0 v)) :
    (∫ v, φ v * dressed a (D.grid ε n) v) = ∫ v, φ v * dressed a f v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : n*D.stepSize ε ≤ D.T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
        (D.step_pos hε.1).le).trans ht
    have hh : SupBound (D.grid ε n) D.L := (D.grid_cubic hε h').sup (I := []) (by simp)
    have hc := hφ.regular (D.power.tilted_cutoff hε.1) D.soft D.gaussian hh hm hi
    rw [tilted_angles] at hc
    have he (v) : φ v * dressed a (D.grid ε (n+1)) v = φ v * dressed a (D.grid ε n) v +
        D.stepSize ε * (φ v * thermal a 0 v * regularCollision (D.angles ε) γ a (D.grid ε n) v) := by
      rw [grid_succ]
      unfold dressed forwardStep
      ring
    simp_rw [he]
    rw [angles,integral_add (hh.dressed_integrable hi) (hc.1.const_mul _),integral_const_mul,
      hc.2,mul_zero,add_zero,ih h']

theorem ApproxLimit.invariant {D : LocalData b γ a f} (U : D.ApproxLimit) (ht : t ∈ Icc 0 D.T)
    (hφ : CollisionInvariant φ) (hm : Measurable φ)
    (hi : Integrable (fun v => φ v * thermal a 0 v)) :
    (∫ v, φ v * dressed a (U.H t) v) = ∫ v, φ v * dressed a f v := by
  have hl : Tendsto (fun n => ∫ v, φ v * dressed a (D.path (U.ε n) t) v) atTop
      (𝓝 (∫ v, φ v * dressed a (U.H t) v)) := by
    have hh (n) : SupBound (D.path (U.ε n) t) D.L :=
      (D.path_cubic (U.range n) ht).sup (I := []) (by simp)
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((hh n).dressed_integrable hi).aestronglyMeasurable)
      (hi.norm.mul_const D.L) ?_ ?_
    · intro n
      filter_upwards with v
      rw [dressed,← mul_assoc,norm_mul,Real.norm_eq_abs (D.path _ _ _)]
      exact mul_le_mul_of_nonneg_left ((hh n).bound v) (norm_nonneg _)
    filter_upwards with v
    exact ((U.pointwise t ht v).const_mul _).const_mul _
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  exact (D.grid_invariant (U.range n)
    ((D.time_le (U.range n).1 ht.1).trans ht.2) hφ hm hi).symm

end LocalData

end FengWangKac.Boltzmann
