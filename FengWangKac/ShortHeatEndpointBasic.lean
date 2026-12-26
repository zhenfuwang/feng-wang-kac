import FengWangKac.ShortHeatEquation
import FengWangKac.ShortHeatMoment

/-!
# Testing a heat-regularized density

The short-time logarithmic pairing places the heat operator on the
test density. A Gaussian envelope makes polynomially growing observables
integrable in this formulation.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortLog

open ShortHeat

def pairing (f g : Velocity → ℝ) (s : ℝ) := ∫ v, logDensity f v * flow g s v

variable {s α M : ℝ} {φ g : Velocity → ℝ}

theorem mul_flow_integrable (hα : 0 < α) (hg : Admissible α g)
    (hs : 0 < s) (hm : Measurable φ) (hb : ∀ v, ‖φ v‖ ≤ M * bracket v ^ 2) :
    Integrable (fun v => φ v * flow g s v) := by
  refine ((MomentGrowth.gaussian_power 2 spread (decay_pos hα hs)).const_mul M).mono'
    (hm.aestronglyMeasurable.mul (flow_space hg.integrable hs).continuous.aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hg.flow_pos hs v).le,← mul_assoc]
  exact mul_le_mul (hb v) (hg.flow_upper hα hs le_rfl v) (hg.flow_pos hs v).le
    ((norm_nonneg _).trans (hb v))

end FengWangKac.ShortLog
