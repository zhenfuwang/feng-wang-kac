import FengWangKac.FluxCutoff
import FengWangKac.Kernel

/-!
# Angular derivatives on relative velocity space

A smooth compact radial weight permits the use of ordinary Euclidean
integration by parts on every angular shell. The rotation fields are
tangent to the spheres and preserve volume.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace FengWangKac.Rotation

def axis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

def rot (i : Fin 3) (x : Velocity) : Velocity := cross (axis i) x

def X (i : Fin 3) (g : Velocity → ℝ) (x : Velocity) : ℝ :=
  fderiv ℝ g x (rot i x)

def lap (g : Velocity → ℝ) (x : Velocity) : ℝ :=
  ∑ i : Fin 3, X i (X i g) x

def avg (ρ g : Velocity → ℝ) : ℝ := ∫ x, ρ x * g x

structure Weight (ρ : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  nonneg : ∀ x, 0 ≤ ρ x
  even : ∀ x, ρ (-x) = ρ x
  tangent : ∀ i x, X i ρ x = 0

end FengWangKac.Rotation
