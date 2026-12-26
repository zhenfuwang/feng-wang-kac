import FengWangKac.KacPathConservation
import FengWangKac.KacDiffusionGenerator

/-!
# Pathwise conservation for the Itô operator

For a coincident pair both the drift and all columns vanish by the
chosen extension at zero. For a distinct pair the trace calculation
gives the divergence of an identically zero flux. This proves the
needed generator identity at every configuration, even when the
one-time laws need not have densities.
-/

noncomputable section
open MeasureTheory Set Finset
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ}

namespace KacDiffusion

theorem generator_comp_momentumEnergy {ψ : Velocity × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (V : Configuration N) : generator (ψ ∘ momentumEnergy) V = 0 := by
  rw [generator,systemDrift_eq,map_sum,mul_sum,← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [map_sum,mul_sum,← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  by_cases hv : V i = V j
  · simp [hv,pairDrift,drift,column,pairNoise,sigma_apply,second]
  · rw [pair_generator (hψ.comp contDiff_momentumEnergy) hv,
      kacPairFlux_comp_momentumEnergy (hψ.differentiable (by simp))]
    simp [particleDivergence,particleGradient,gradient_fun_const]

end KacDiffusion

/-- Conservation in Section 1.2 for the stochastic coefficients, from
the integrated martingale identity and almost sure path continuity. -/
theorem KacPathIdentity.ae_momentumEnergy_ito {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℝ → Ω → Configuration N}
    (h : KacPathIdentity μ X KacDiffusion.generator)
    (hc : ∀ᵐ x ∂μ, ContinuousOn (fun t => X t x) (Ici 0)) :
    ∀ᵐ x ∂μ, ∀ t, 0 ≤ t → momentumEnergy (X t x) = momentumEnergy (X 0 x) :=
  h.ae_momentumEnergy_of_invariant
    (fun _ hψ => KacDiffusion.generator_comp_momentumEnergy hψ) hc

end FengWangKac
