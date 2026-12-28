import FengWangKac.SharpBorelLift
import FengWangKac.SharpLocalBlock

/-! # The velocity-space entropy of the lifted marginal equals the likelihood entropy -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}
variable {f : Velocity → ℝ} {R : Configuration n → ℝ}

theorem lift_marginal (hf : PositiveDensity f) (hk : k ≤ n) :
    marginalDensity hk (liftDensity f R) =
      liftDensity f (marginal (hf.law : Measure Velocity) hk R) := by
  funext x
  change (∫ y, liftDensity f R (joinBlocks (splitIndex hk) (x,y))) =
    tensorDensity f x * ∫ y, R (append hk x y) ∂iid (hf.law : Measure Velocity) (n-k)
  rw [reference_integral hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [liftDensity,tensorDensity_joinBlocks,mul_assoc]
  rfl

theorem lift_block (hf : PositiveDensity f) (hk : k ≤ n) :
    blockD (liftDensity f R) f k = entropy (hf.law : Measure Velocity) hk R := by
  rw [blockD_eq hk,lift_marginal hf,totalEntropy,lift_entropy hf,entropy,reference_integral hf]

end FengWangKac.Sharp.Borel
