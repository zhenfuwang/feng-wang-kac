import FengWangKac.BoltzmannScorePowerStatic

/-! # Lower semicontinuity via a quadratic supporting inequality -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

theorem supporting (hn : 0 < ν₀) (hz : 0 ≤ Z) (ha : 0 ≤ A) :
    A^ν₀ * Z^2 ≤ (2/(2+ν₀)) * (Z^2*Z^ν₀) + (ν₀/(2+ν₀)) * (A^2*A^ν₀) := by
  have hp : 0 < 2+ν₀ := by positivity
  have hh := Real.geom_mean_le_arith_mean2_weighted
    (by positivity : (0:ℝ) ≤ 2/(2+ν₀)) (by positivity : 0 ≤ ν₀/(2+ν₀))
    (Real.rpow_nonneg hz (2+ν₀)) (Real.rpow_nonneg ha (2+ν₀))
    (by rw [← add_div, div_self hp.ne'])
  rw [← Real.rpow_mul hz,← Real.rpow_mul ha,mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne',Real.rpow_two,Real.rpow_add_of_nonneg hz (by norm_num) hn.le,
    Real.rpow_add_of_nonneg ha (by norm_num) hn.le,Real.rpow_two,Real.rpow_two,mul_comm (Z^2)] at hh
  exact hh

theorem quadratic (hn : 0 < ν₀) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hw : 0 ≤ X) :
    X * A^ν₀ * min P Q * Z^2 ≤
      (2/(2+ν₀)) * (X * Q * Z^2 * Z^ν₀) +
      (ν₀/(2+ν₀)) * (X * A^ν₀ * (P * A^2)) := by
  have h := mul_le_mul_of_nonneg_left (supporting hn hz ha) (mul_nonneg hw (le_min hp hq))
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right P Q)
    (by positivity : 0 ≤ 2/(2+ν₀)*X*Z^2*Z^ν₀)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left P Q)
    (by positivity : 0 ≤ ν₀/(2+ν₀)*X*A^2*A^ν₀)
  linarith only [h,h₁,h₂]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
