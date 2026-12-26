import FengWangKac.KacReciprocal
import FengWangKac.KacAngularEstimateBasic

/-!
# A scalar estimate for angular testing with a bounded convex function

Completing two squares leaves a diagonal cutoff cost with no density
factor and a commutator error divided by one plus the density. This
avoids either pointwise bound on the density.
-/

noncomputable section
open Real Set

namespace FengWangKac.KacReciprocal

private theorem squares {a : ℝ} (ha : 0 < a) (x y j : ℝ) :
    0 ≤ 2 * (x-y) * (a*x+j) + a*y^2 + j^2 / a := by
  apply nonneg_of_mul_nonneg_left _ ha
  rw [add_mul, div_mul_cancel₀ _ ha.ne']
  linarith only [sq_nonneg (a*(x-y)+j), sq_nonneg (a*x)]

theorem component_nonneg {a l w z u : ℝ} (hl : 0 < l) (ha : l ≤ a)
    (hw : w ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hu : 0 ≤ u) (p b e : ℝ) :
    0 ≤ w * (z^2 * (2 * (1+u)⁻¹ ^ 3 * p) + 2*z*reciprocalSlope u*b) * (a*p+e)
      + a*b^2 + l⁻¹ * (e^2 / (1+u)) := by
  let q := (1+u)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have ha' := hl.trans_le ha
  have hw' := hw.1
  have hs := mul_nonneg (by positivity : 0 ≤ w*q^3)
    (squares ha' (z*p) ((1+u)*b) (z*e))
  have he : w*q^3*(2*(z*p-(1+u)*b)*(a*(z*p)+z*e)+a*((1+u)*b)^2+(z*e)^2/a) =
      w * (z^2 * (2 * (1+u)⁻¹ ^ 3 * p) + 2*z*reciprocalSlope u*b) * (a*p+e)
      + (w*q)*(a*b^2) + (w * z^2 * q^2) * (a⁻¹ * (e^2 / (1+u))) := by
    unfold reciprocalSlope q
    field_simp
    ring
  rw [he] at hs
  refine hs.trans (add_le_add (add_le_add le_rfl
    (mul_le_of_le_one_left (by positivity) (mul_le_one₀ hw.2 hq.le hq'))) ?_)
  have hz' : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hle := mul_le_one₀ (mul_le_one₀ hw.2 (sq_nonneg _) hz') (sq_nonneg _)
    (pow_le_one₀ hq.le hq')
  exact (mul_le_of_le_one_left (by positivity) hle).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hl ha) (by positivity))

end FengWangKac.KacReciprocal
