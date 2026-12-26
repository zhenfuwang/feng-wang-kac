import FengWangKac.MomentGrowthDirected
import FengWangKac.FluxTruncation

/-!
# Moment production at short relative speeds

The score representation of the directed action uses a radial cutoff
in the displacement. This keeps the two-particle symmetry intact.
-/

noncomputable section
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

def nearDirected (n : ℕ) (v w : Velocity) :=
  fluxCutoff 2 (v-w) * directed n v w

def nearScore (n : ℕ) (f : Velocity → ℝ) (v w : Velocity) :=
  -fluxCutoff 2 (v-w) * bracket v ^ (n+2) *
    ⟪v,coulomb (v-w) (logGradient f v - logGradient f w)⟫_ℝ

theorem cutoff_swap (v w : Velocity) : fluxCutoff 2 (v-w) = fluxCutoff 2 (w-v) := by
  simp only [fluxCutoff,bracket,norm_sub_rev v w]

end FengWangKac.MomentGrowth
