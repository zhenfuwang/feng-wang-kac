import FengWangKac.LandauCutLaw
import FengWangKac.KacAngularBasic
import FengWangKac.RotationCalculus
import FengWangKac.BernsteinCutoff

/-! # Smooth Coulomb kernels retaining the radial null direction -/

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

def radius (ε : ℝ) (z : Velocity) := √(ε^2 + ‖z‖^2)

def scalar (ε : ℝ) (z : Velocity) := (radius ε z ^ 3)⁻¹

def kernel (ε : ℝ) (p q z : Velocity) :=
  scalar ε z * ⟪cross z p,cross z q⟫_ℝ

theorem radius_pos (he : 0 < ε) (z : Velocity) : 0 < radius ε z := by
  unfold radius
  positivity

theorem radius_sq (ε : ℝ) (z : Velocity) :
    radius ε z ^ 2 = ε^2 + ‖z‖^2 := Real.sq_sqrt (by positivity)

theorem radius_le (ε : ℝ) (z : Velocity) : ‖z‖ ≤ radius ε z := by
  have hr : 0 ≤ radius ε z := sqrt_nonneg _
  nlinarith [radius_sq ε z,sq_nonneg ε]

theorem scalar_pos (he : 0 < ε) (z : Velocity) : 0 < scalar ε z :=
  inv_pos.mpr (pow_pos (radius_pos he z) _)

theorem radius_smooth (he : 0 < ε) : ContDiff ℝ ∞ (radius ε) :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt (fun _ => by positivity)

theorem scalar_smooth (he : 0 < ε) : ContDiff ℝ ∞ (scalar ε) :=
  ((radius_smooth he).pow 3).inv fun z => (pow_pos (radius_pos he z) 3).ne'

theorem cross_smooth (p : Velocity) : ContDiff ℝ ∞ (fun z => cross z p) :=
  (cross.flip p).toContinuousLinearMap.contDiff

theorem kernel_smooth (he : 0 < ε) (p q : Velocity) : ContDiff ℝ ∞ (kernel ε p q) :=
  (scalar_smooth he).mul ((cross_smooth p).inner ℝ (cross_smooth q))

theorem kernel_comm (ε : ℝ) (p q z : Velocity) : kernel ε p q z = kernel ε q p z := by
  unfold kernel
  rw [real_inner_comm]

theorem kernel_diag (ε : ℝ) (p z : Velocity) :
    kernel ε p p z = scalar ε z * ‖cross z p‖^2 := by
  rw [kernel,real_inner_self_eq_norm_sq]

end Cut

end Landau

end FengWangKac
