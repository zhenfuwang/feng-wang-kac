import FengWangKac.InitialBernsteinData
import FengWangKac.MaxwellianEntropy
import FengWangKac.SharpInitialData

/-! # Initial data with a locally Lipschitz gradient and quantitative curvature control -/

noncomputable section
open MeasureTheory Real Set
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
variable {a : InitialBounds} {f : Velocity → ℝ} {K : ℝ}

/-- Absolute curvature control is expressed by local Lipschitz bounds.
The entropy and Fisher parameters may be upper bounds. -/
structure Admissible (a : InitialBounds) (f : Velocity → ℝ) : Prop extends InitialControl a f where
  entropy : velocityEntropy f maxwellian ≤ a.H₀ + log maxwellianScale + 3/2
  fisher : (∫ v, ‖logGradient f v‖^2 * f v) ≤ a.I₀

theorem admissible (hi : InitialDensity a f) : Admissible a f :=
  ⟨hi.control,hi.velocityEntropy_maxwellian.le,hi.fisher.le⟩

theorem score_continuous (hi : InitialControl a f) : Continuous (logGradient f) := by
  have he : logGradient f = fun v => (f v)⁻¹ • gradient f v := by
    ext v : 1
    rw [gradient_eq_density_smul_logGradient hi.differentiable hi.pos,inv_smul_smul₀ (hi.pos v).ne']
  rw [he]
  exact (hi.continuous.inv₀ fun v => (hi.pos v).ne').smul (InitialBernstein.gradient_continuous hi)

theorem Admissible.absolute_gradient_bound (hi : Admissible a f)
    (hu : ∀ v, f v ≤ K) (v : Velocity) :
    ‖gradient f v‖ ≤ K * a.L₁ * bracket v := by
  rw [gradient_eq_density_smul_logGradient hi.differentiable hi.pos,norm_smul,
    Real.norm_of_nonneg (hi.nonneg v),mul_assoc]
  exact mul_le_mul (hu v) (hi.gradient_bound v) (norm_nonneg _) ((hi.nonneg v).trans (hu v))

theorem Admissible.fisher_int (hi : Admissible a f) :
    Integrable (fun v => ‖logGradient f v‖^2 * f v) :=
  (hi.toBasicData.fisher (score_continuous hi.toInitialControl)).1

end Landau

end FengWangKac
