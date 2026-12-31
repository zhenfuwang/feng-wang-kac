import FengWangKac.BoltzmannHSLxlTransmit
import FengWangKac.BoltzmannHSUatDerivative

/-! # Bounded projections and the closed class of evolving tests -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

open Continuation.Viscosity Continuation.Viscosity.Comparison
variable {F G : E → ℝ} {X : Cloud A Ω T C}

structure Cloud.Bounded (X : Cloud A Ω T C) (R D : ℝ) : Prop where
  obs : ∀ t, 0 ≤ t → ∀ᵐ ω ∂X.μ t, ‖X.Y t ω‖ ≤ R
  drift : ∀ t, 0 ≤ t → (∫ ω, ‖X.B t ω‖ ∂X.μ t) ≤ D
  radius : 0 ≤ R
  positive : 0 ≤ D

variable (hX : X.Bounded R D)

include hX in
theorem Cloud.Bounded.test_int (ht : 0 ≤ t) (hF : Continuous F) :
    Integrable (fun ω => F (X.Y t ω)) (X.μ t) := by
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hF.continuousOn
  refine (integrable_const L).mono' (hF.measurable.comp (X.hm t ht)).aestronglyMeasurable ?_
  filter_upwards [hX.obs t ht] with ω hω
  exact hL _ (by simpa [Metric.mem_closedBall] using hω)

include hX in
theorem Cloud.Bounded.response_int (ht : 0 ≤ t) (hF : ContDiff ℝ 1 F) :
    Integrable (fun ω => fderiv ℝ F (X.Y t ω) (X.B t ω)) (X.μ t) := by
  have hc := hF.continuous_fderiv le_rfl
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hc.continuousOn
  refine ((X.hb t ht).norm.const_mul L).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((hc.measurable.comp (X.hm t ht)).aestronglyMeasurable).prodMk
        (X.hb t ht).aestronglyMeasurable)) ?_
  filter_upwards [hX.obs t ht] with ω hω
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (hL _ (by simpa [Metric.mem_closedBall] using hω)) (norm_nonneg _))

include hX in
theorem Cloud.Bounded.test_diff (ht : 0 ≤ t) (hF : Continuous F) (hG : Continuous G)
    (hh : ∀ y, ‖y‖ ≤ R → ‖F y - G y‖ ≤ ε) :
    ‖X.test F t - X.test G t‖ ≤ ε := by
  rw [Cloud.test,Cloud.test,← integral_sub (hX.test_int ht hF) (hX.test_int ht hG)]
  have hi := norm_integral_le_of_norm_le (integrable_const (μ := X.μ t) ε)
    (f := fun ω => F (X.Y t ω) - G (X.Y t ω))
    ((hX.obs t ht).mono fun ω hω => hh _ hω)
  simpa using hi

include hX in
theorem Cloud.Bounded.response_diff (ht : 0 ≤ t) (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (hε : 0 ≤ ε)
    (hh : ∀ y, ‖y‖ ≤ R → ∀ v, ‖fderiv ℝ F y v - fderiv ℝ G y v‖ ≤ ε*‖v‖) :
    ‖X.response F t - X.response G t‖ ≤ ε*D := by
  rw [Cloud.response,Cloud.response,← integral_sub (hX.response_int ht hF) (hX.response_int ht hG)]
  calc
    _ ≤ ∫ ω, ε*‖X.B t ω‖ ∂X.μ t :=
      norm_integral_le_of_norm_le ((X.hb t ht).norm.const_mul ε)
        ((hX.obs t ht).mono fun _ hω => hh _ hω _)
    _ ≤ ε*D := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hX.drift t ht) hε

end Transport
end FengWangKac.Boltzmann
