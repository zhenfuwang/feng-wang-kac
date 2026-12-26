import FengWangKac.KacAngularBasic

/-!
# Scalar absorption for the angular entropy flux

Keep an arbitrary fraction of the positive term. The two errors are
quadratic in the angular derivative of the cutoff and the commutator.
The coefficient on the first error needs only an upper density bound
and control of the logarithm.
-/

noncomputable section
open Set

namespace FengWangKac

private theorem angular_absorb {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (P Q Y : ℝ) :
    (1 - δ) * (t * P ^ 2) ≤
      (P + Q) * (t * P + Y) + (1 / δ + 1) * (t * Q ^ 2) + (1 / δ + 1) / t * Y ^ 2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 * δ * t by positivity)
  rw [← sub_nonneg]
  convert add_nonneg (add_nonneg (sq_nonneg (δ*t*P+t*Q)) (sq_nonneg (δ*t*P+Y)))
    (add_nonneg (mul_nonneg hδ.le (sq_nonneg (t*Q+Y)))
      (mul_nonneg (by positivity : 0 ≤ 1 + δ)
        (add_nonneg (sq_nonneg (t*Q)) (sq_nonneg Y)))) using 1
  field_simp
  ring

theorem angular_young {δ w z x r u a e l U b D : ℝ} (hδ : 0 < δ)
    (hw : w ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hu : u ≤ U)
    (hl : 0 < l) (ha : l ≤ a * u) (hp : 0 < u) (hb : |b| ≤ D) :
    (1 - δ) * (w * z ^ 2 * (a * x ^ 2 * u)) ≤
      w * (z ^ 2 * x + 2 * z * b * r) * (a * (u * x) + e) +
      ((1 / δ + 1) * 4 * D ^ 2 * U) * (a * r ^ 2) + ((1 / δ + 1) / l) * e ^ 2 := by
  have ht := hl.trans_le ha
  have hapos : 0 < a := pos_of_mul_pos_left ht hp.le
  have h := mul_le_mul_of_nonneg_left (angular_absorb hδ ht (z*x) (2*b*r) (z*e)) hw.1
  have h₁ : w * ((1 / δ + 1) * (a * u * (2*b*r) ^ 2)) ≤
      ((1 / δ + 1) * 4 * D ^ 2 * U) * (a * r ^ 2) := by
    apply (mul_le_of_le_one_left (by positivity) hw.2).trans
    have hsq : b ^ 2 ≤ D ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg b) hb 2
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul hsq hu hp.le (sq_nonneg _)) (show 0 ≤ (1/δ+1)*4*a*r^2 by positivity)
    linarith only [h']
  have h₂ : w * ((1 / δ + 1) / (a * u) * (z*e)^2) ≤ ((1 / δ + 1) / l) * e ^ 2 := by
    apply (mul_le_of_le_one_left (by positivity) hw.2).trans
    rw [mul_pow]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hl ha)
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hz.1 hz.2)) (by positivity) (by positivity)
  linarith only [h,h₁,h₂]

end FengWangKac
