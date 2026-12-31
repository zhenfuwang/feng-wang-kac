import FengWangKac.BoltzmannCenterIntegrated

/-! # Fisher information with a fourth-order velocity weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

def weight (v : Velocity) := (1 + ‖v‖^2)^2

def info (f : Velocity → ℝ) := 4 * ∫ v, weight v * energyDensity (amplitude f) v

theorem weight_pos (v : Velocity) : 0 < weight v := by unfold weight; positivity

theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

theorem info_nonneg (f : Velocity → ℝ) : 0 ≤ info f :=
  mul_nonneg (by norm_num) (integral_nonneg fun v => mul_nonneg (weight_pos v).le
    (sq_nonneg _))

end FengWangKac.Boltzmann.Fisher.Weighted
