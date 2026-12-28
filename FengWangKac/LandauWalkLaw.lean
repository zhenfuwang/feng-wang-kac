import FengWangKac.LandauWalkFamily
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation of an average over a bounded velocity law -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}

structure Law (R : ℝ) where
  measure : Measure Velocity
  probability : IsProbabilityMeasure measure
  bound : ∀ᵐ w ∂measure, ‖w‖ ≤ R

attribute [instance] Law.probability

def mean (ρ : Law R) (g : Velocity → Velocity → ℝ) (x : Velocity) :=
  ∫ w, g w x ∂ρ.measure

variable {ρ : Law R}

omit [NormedSpace ℝ E] in
theorem Law.integrable (ρ : Law R) {k : Velocity → E} (hk : Continuous k) :
    Integrable k ρ.measure := by
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:Velocity) R).exists_bound_of_continuousOn
    hk.continuousOn
  refine (integrable_const B).mono' hk.aestronglyMeasurable ?_
  filter_upwards [ρ.bound] with w hw
  exact hb w (by simpa using hw)

theorem Family.integrable (h : Family g₀) (ρ : Law R) (x : Velocity) :
    Integrable (fun w => g₀ w x) ρ.measure :=
  ρ.integrable ((h.joint []).comp (continuous_id.prodMk continuous_const))

theorem Family.mean_derivative (h : Family g₀) (ρ : Law R) (x : Velocity) :
    Integrable (fun w => fderiv ℝ (g₀ w) x) ρ.measure ∧
    HasFDerivAt (mean ρ g₀) (∫ w, fderiv ℝ (g₀ w) x ∂ρ.measure) x := by
  have hi : Integrable (fun w => fderiv ℝ (g₀ w) x) ρ.measure :=
    ρ.integrable (h.derivative.comp (continuous_id.prodMk continuous_const))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:Velocity) R).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn h.derivative.continuousOn
  refine ⟨hi,hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y w => g₀ w y) (F' := fun y w => fderiv ℝ (g₀ w) y) zero_lt_one
    (Eventually.of_forall fun y => (h.integrable ρ y).1) (h.integrable ρ x)
    hi.1 ?_ (integrable_const B) ?_⟩
  · filter_upwards [ρ.bound] with w hw y hy
    exact hB (w,y) ⟨by simpa using hw,ball_subset_closedBall hy⟩
  exact ae_of_all _ fun w y _ => ((h.regular w).differentiable (by simp) y).hasFDerivAt

end Walk

end Landau

end FengWangKac
