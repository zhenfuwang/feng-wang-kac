import FengWangKac.LandauWalkSolution

/-! # Normalized volume on the partner velocity ball -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def domain (R : ℝ) := closedBall (0:Velocity) R

def size (R : ℝ) := volume.real (domain R)

theorem size_pos (hr : 0 < R) : 0 < size R :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne

def law (hr : 0 < R) : Law R where
  measure := (volume (domain R))⁻¹ • volume.restrict (domain R)
  probability := by
    constructor
    rw [Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  bound := by
    have h : ∀ᵐ w ∂volume.restrict (domain R), ‖w‖ ≤ R := by
      filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0:Velocity)) (ε := R))]
        with w hw
      simpa [domain] using hw
    rw [ae_iff,Measure.smul_apply,ae_iff.mp h,smul_zero]

theorem law_full (hr : 0 < R) (he : Supported f R) :
    (∫ w, size R * f w ∂(law hr).measure) = ∫ w, f w := by
  have h : ∀ x ∉ domain R, f x = 0 := by
    intro x hx
    exact he x (by simpa [domain] using hx)
  change (∫ w, size R * f w ∂(volume (domain R))⁻¹ • volume.restrict (domain R)) = _
  rw [integral_smul_measure,ENNReal.toReal_inv,integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero h,smul_eq_mul]
  exact inv_mul_cancel_left₀ (size_pos hr).ne' _

end Cut

end Landau

end FengWangKac
