import FengWangKac.RotationPairGradient
import FengWangKac.FisherPairBasic

/-!
# Fisher multipliers of the centered pair

Taking the trace of the two logarithmic Hessians doubles the sum of
the original traces. The parallelogram identity gives the same factor
of two for the sum of the squared gradients.
-/

noncomputable section
open Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation

variable {f : Velocity → ℝ}

theorem fisherMultiplier_centered (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (c r : Velocity) :
    fisherMultiplier f (c+r) + fisherMultiplier f (c-r) =
      variation (fun y => log (centeredProduct f y r)) c +
      variation (fun y => log (centeredProduct f c y)) r := by
  have hs := (Pair.score_smooth hf hp).differentiable (by simp)
  have hc := Pair.center_hasDeriv hs c r
  have hr := Pair.relative_hasDeriv hs c r
  have he : gradient (fun y => log (centeredProduct f y r)) =
      fun y => logGradient f (y+r) + logGradient f (y-r) :=
    funext fun y => logGradient_center hf hp y r
  have he' : gradient (fun y => log (centeredProduct f c y)) =
      fun y => logGradient f (c+y) - logGradient f (c-y) :=
    funext (logGradient_relative hf hp c)
  rw [variation,variation,he,he',FisherPair.divergence_trace hc.differentiableAt,
    FisherPair.divergence_trace hr.differentiableAt,hc.fderiv,hr.fderiv,map_add,
    fisherMultiplier,fisherMultiplier,FisherPair.divergence_trace (hs (c+r)),
    FisherPair.divergence_trace (hs (c-r)),norm_add_sq_real,norm_sub_sq_real]
  ring

end FengWangKac.Rotation
