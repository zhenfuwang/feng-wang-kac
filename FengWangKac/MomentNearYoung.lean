import FengWangKac.MomentNearWeight
import FengWangKac.FluxTailPair
import FengWangKac.GeneratorIntegral
import FengWangKac.ContinuumBasic
import FengWangKac.LandauBilinear

/-!
# Absorbing the close-pair moment term by entropy production

On exchange of the two velocities the two powers occur as a
difference. Young's inequality uses a parameter proportional to
the reciprocal of the high moment.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

variable {f : Velocity → ℝ}

theorem near_score_sum (n : ℕ) (v w : Velocity) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) :
    nearScore n f v w + nearScore n f w v =
      -⟪nearDifference n v w • v,
        coulomb (v-w) (maxwellianScore f v - maxwellianScore f w)⟫_ℝ := by
  let q := logGradient f v - logGradient f w
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply (v-w)
  have he : coulomb (v-w) (maxwellianScore f v - maxwellianScore f w) = A q := by
    simp only [maxwellianScore,logGradient_maxwellian_ratio hd hp]
    rw [add_sub_add_comm,← hA,map_add,hA (v-w),coulomb_radial,add_zero]
  have hq : coulomb (w-v) (logGradient f w - logGradient f v) = -A q := by
    rw [← neg_sub v, coulomb_even, ← neg_sub (logGradient f v), ← hA,map_neg]
  have ha : ⟪v,A q⟫_ℝ = ⟪w,A q⟫_ℝ := by
    rw [← sub_eq_zero, ← inner_sub_left, hA, coulomb_orthogonal]
  rw [he, nearScore,nearScore,hq,← cutoff_swap v w,inner_neg_right,
    ← hA (logGradient f v - logGradient f w), real_inner_smul_left,nearDifference]
  unfold q at ha ⊢
  rw [ha]
  ring

theorem near_young (n : ℕ) (v w : Velocity) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) {ε : ℝ} (hε : 0 < ε) :
    (nearScore n f v w + nearScore n f w v) * (f v * f w) ≤
      (ε * nearFactor n) * ((bracket v ^ (n+4) * f v) * (bracket w ^ (n+1) * f w)) +
        (4 * ε)⁻¹ * landauDissipationDensity f (v,w) := by
  rw [near_score_sum n v w hd hp]
  let q := maxwellianScore f v - maxwellianScore f w
  have hy := coulomb_young hε (v-w) (nearDifference n v w • v) q
  rw [← coulomb_symmetric _ q q] at hy
  have h := hy.trans (add_le_add (mul_le_mul_of_nonneg_left (near_weight n v w) hε.le) le_rfl)
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg (hp v).le (hp w).le)).trans_eq ?_
  change _ = _ + _ * (⟪q,coulomb (v-w) q⟫_ℝ * f v * f w)
  ring

end FengWangKac.MomentGrowth
