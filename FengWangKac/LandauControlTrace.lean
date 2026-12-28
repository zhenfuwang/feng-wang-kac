import FengWangKac.LandauControlBounds
import FengWangKac.HigherTraceDifference
import FengWangKac.HigherBernsteinBasic

/-! # Finite differences at the initial time under local gradient control -/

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

open InitialBernstein

theorem initial_quotient (hi : InitialControl a (u 0)) (i : Fin 3) (v : Velocity)
    (hr : 0 < r) :
    dist ((u 0 (v+r • basis i) - u 0 v) / r) (D (basis i) (u 0) v) ≤ curvatureBound a * r := by
  have h := residual_initial hi v (v + r • basis i)
  rw [InitialBernstein.residual,add_sub_cancel_left,real_inner_smul_right,gradient_inner,norm_smul,
    Real.norm_of_nonneg hr.le,norm_basis,mul_one] at h
  rw [Real.dist_eq,div_sub' hr.ne',abs_div,abs_of_pos hr,div_le_iff₀ hr]
  simpa only [sub_add_eq_sub_sub,sq,mul_assoc] using h

end Landau

end FengWangKac
