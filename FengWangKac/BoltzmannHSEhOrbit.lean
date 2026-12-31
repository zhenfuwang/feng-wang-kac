import FengWangKac.BoltzmannHSEhConvergence
import FengWangKac.BoltzmannAppendixJetTime
import FengWangKac.BoltzmannAppendixRoughDatum

/-! # Continuity in time of the curvature integral along a regularized cutoff orbit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Hessian
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized

variable {a s K L R T Λ γ : ℝ} {g : Velocity → ℝ} {b : Angular}
variable {u : ℝ → Velocity → ℝ}
variable {p c C A : ℝ} {f : Velocity → ℝ} {v : Velocity}
variable {ι : Type*} {l : Filter ι} {U : ι → Velocity → ℝ}

theorem tendsto_covectors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → Velocity →L[ℝ] E} {G : Velocity →L[ℝ] E}
    (h : ∀ x, Tendsto (fun i => F i x) l (𝓝 (G x))) :
    Tendsto F l (𝓝 G) := by
  let d (k : Fin 3) (i : ι) := ‖(F i - G) (basis k)‖
  have hd (k : Fin 3) : Tendsto (d k) l (𝓝 0) := by
    simpa only [d,ContinuousLinearMap.sub_apply,sub_self,norm_zero] using
      ((h (basis k)).sub_const (G (basis k))).norm
  have hsum : Tendsto (fun i => 3 * ∑ k, d k i) l (𝓝 0) := by
    simpa using (tendsto_finset_sum Finset.univ (fun k _ => hd k)).const_mul (3:ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun i => norm_nonneg (F i - G)) (fun i => basis_bound _ ?_) hsum
  intro k
  exact Finset.single_le_sum (f := fun j => d j i) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)

theorem total_continuous (hp : p ∈ Icc (0:ℝ) 2) (h : Orbit b γ u T s) :
    ContinuousOn (fun t => total p (u t)) (Icc 0 T) := by
  obtain ⟨C',L',hd⟩ := h.rough
  intro t ht
  refine total_tendsto_of_eventually (U := u) (L := L') hp
    ⟨(hd t ht).slice.bounds,(hd t ht).smooth⟩ ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨_,_,(hd r hr).slice,(hd r hr).smooth⟩
  · intro v
    exact (h.equation.value ht v).continuousWithinAt
  · intro v
    exact tendsto_covectors fun ξ => (h.equation.first_direction ht v ξ).continuousWithinAt
  intro v
  exact tendsto_covectors fun ξ => tendsto_covectors fun η =>
    (h.equation.second_direction ht (fun _ hr => h.smooth hr)
      (h.smooth_velocity ht) v ξ η).continuousWithinAt

end FengWangKac.Boltzmann.Fisher.Hessian
