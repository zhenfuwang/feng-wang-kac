import FengWangKac.ParallelRegularity

/-!
# The weighted score observables in Lemma 5.12

The vector observable is the divergence against the reference density
of the three constant modes multiplied by the weight. The scalar
observable is the corresponding divergence of the radial mode.
-/

noncomputable section
open scoped InnerProductSpace

namespace FengWangKac

def weightScore (f : Velocity → ℝ) (v : Velocity) : Velocity :=
  gradient weight v + weight v • logGradient f v

def radialWeightScore (f : Velocity → ℝ) (v : Velocity) : ℝ :=
  velocityDivergence (fun w => weight w • w) v + weight v * ⟪v, logGradient f v⟫_ℝ

end FengWangKac
