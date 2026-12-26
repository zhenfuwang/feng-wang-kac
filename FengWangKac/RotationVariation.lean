import FengWangKac.RotationCalculus
import FengWangKac.BernsteinMixed

/-!
# Scalar first variation and its linearization

The logarithm h is regarded as a function of one velocity, either
a center or a relative coordinate. The derivative of the first
variation in direction Y is the negative weighted Laplacian of Y.
-/

noncomputable section
open scoped InnerProductSpace

namespace FengWangKac.Rotation

def variation (h : Velocity → ℝ) (x : Velocity) :=
  -velocityDivergence (gradient h) x - ‖gradient h x‖^2 / 2

def linearVariation (h Y : Velocity → ℝ) (x : Velocity) :=
  -velocityDivergence (gradient Y) x - ⟪gradient h x, gradient Y x⟫_ℝ

end FengWangKac.Rotation
