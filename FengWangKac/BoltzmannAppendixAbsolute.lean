import FengWangKac.BoltzmannAppendixSign

/-! # An integrated absolute-value chain rule including the zero set -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open KacResolventConvex

theorem tested_chain (hst : s ≤ t) (hc : ContinuousOn H (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt H (J r) r) (hi : IntervalIntegrable J volume s t) (n : ℕ) :
    IntervalIntegrable (fun r => J r * slopeAbs n (H r)) volume s t ∧
      (∫ r in s..t, J r * slopeAbs n (H r)) =
        approxAbs (1/((n:ℝ)+1)) (H t) - approxAbs (1/((n:ℝ)+1)) (H s) := by
  have hj := hi.mul_continuousOn (g := fun r => slopeAbs n (H r))
    (by rw [uIcc_of_le hst]; exact (slopeAbs_continuous n).comp_continuousOn hc)
  have hm := smooth (show 0 < 1/((n:ℝ)+1) by positivity)
  refine ⟨hj,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (hm.continuous.comp_continuousOn hc) (fun r hr => ?_) hj⟩
  rw [mul_comm]
  exact ((hm.differentiable (by simp) (H r)).hasDerivAt.comp r (hd r hr))

theorem absolute_chain (hst : s ≤ t) (hc : ContinuousOn H (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt H (J r) r) (hi : IntervalIntegrable J volume s t) :
    (∫ r in s..t, signum (H r) * J r) = |H t| - |H s| := by
  have ht : Tendsto (fun n : ℕ => ∫ r in s..t, J r * slopeAbs n (H r)) atTop
      (𝓝 (∫ r in s..t, signum (H r) * J r)) := by
    simp_rw [intervalIntegral.integral_of_le hst]
    refine tendsto_integral_of_dominated_convergence (fun r => ‖J r‖) (fun n => ?_)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hi).norm)
      (fun n => ae_of_all _ fun r => ?_)
      (ae_of_all _ fun r => ?_)
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
        (tested_chain hst hc hd hi n).1).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (slopeAbs_bound _ _)
    rw [mul_comm (signum _)]
    exact (slopeAbs_tendsto (H r)).const_mul (J r)
  simp_rw [fun n => (tested_chain hst hc hd hi n).2] at ht
  exact tendsto_nhds_unique ht ((KacResolventConvex.limit _).sub (KacResolventConvex.limit _))

end Appendix

end FengWangKac.Boltzmann
