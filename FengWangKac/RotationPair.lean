import FengWangKac.RotationPairAngular
import FengWangKac.RotationPairFlux
import FengWangKac.RotationPairVariation

/-!
# The centered pair identity for Fisher information

In center and relative coordinates the collision generator acts only
by rotations of the relative velocity. The change of variables fixes
the radial factor as the reciprocal of twice the cubed relative radius.
-/

noncomputable section
open Real
open scoped ContDiff

namespace FengWangKac.Rotation

variable {f : Velocity → ℝ}

theorem pairDefect_centered (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (c r : Velocity) (hr : r ≠ 0) :
    pairDefect f (c+r) (c-r) * centeredProduct f c r =
      lap (centeredProduct f c) r / (2 * ‖r‖ ^ 3) :=
  (Pair.product_flux hf hp c r hr).trans (Pair.angular_divergence (centeredProduct_smooth hf c) hr)

theorem fisherPair_centered (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x)
    (c r : Velocity) (hr : r ≠ 0) :
    fisherPair f (c+r,c-r) =
      (variation (fun y => log (centeredProduct f y r)) c +
        variation (fun y => log (centeredProduct f c y)) r) *
        lap (centeredProduct f c) r / (2 * ‖r‖ ^ 3) := by
  rw [mul_div_assoc,← pairDefect_centered hf hp c r hr,← fisherMultiplier_centered hf hp c r]
  simp only [fisherPair,centeredProduct,mul_assoc]

end FengWangKac.Rotation
