import FengWangKac.KacReciprocal

/-!
# Estimates for the bounded reciprocal entropy

On the closed positive half line the entropy and its derivative are
bounded by one. The entropy itself is also dominated by the density,
which permits integrable majorants without any spatial cutoff.
-/

noncomputable section
open MeasureTheory Set

namespace FengWangKac

variable {x y : ℝ} {N : ℕ}

theorem hasDerivAt_reciprocal (hx : 0 ≤ x) :
    HasDerivAt reciprocal (reciprocalSlope x) x := by
  have hd := (((hasDerivAt_id' x).const_add (1 : ℝ)).inv
    (by positivity : 1 + x ≠ 0)).sub_const (1 : ℝ)
  simpa only [reciprocal, reciprocalSlope, div_eq_mul_inv, inv_pow, neg_mul, one_mul] using hd

theorem reciprocal_nonpos (hx : 0 ≤ x) : reciprocal x ≤ 0 :=
  sub_nonpos.mpr (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hx))

theorem abs_reciprocal_le_one (hx : 0 ≤ x) : |reciprocal x| ≤ 1 := by
  rw [abs_of_nonpos (reciprocal_nonpos hx), reciprocal, neg_sub]
  exact sub_le_self _ (by positivity)

theorem abs_reciprocalSlope_le_one (hx : 0 ≤ x) : |reciprocalSlope x| ≤ 1 := by
  rw [reciprocalSlope, abs_neg, abs_of_nonneg (sq_nonneg _), inv_pow]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hx))

theorem abs_reciprocal_sub_le (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |reciprocal x - reciprocal y| ≤ |x - y| := by
  have h : reciprocal x - reciprocal y = (y - x) / ((1+x)*(1+y)) := by
    unfold reciprocal
    field_simp
    ring
  rw [h, abs_div, abs_sub_comm y, abs_of_pos (by positivity : 0 < (1+x)*(1+y))]
  exact div_le_self (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hx) (le_add_of_nonneg_right hy))

theorem abs_reciprocal_le (hx : 0 ≤ x) : |reciprocal x| ≤ x := by
  simpa only [show reciprocal 0 = 0 by simp [reciprocal], sub_zero, abs_of_nonneg hx] using
    abs_reciprocal_sub_le hx (le_refl 0)

theorem continuousOn_reciprocal : ContinuousOn reciprocal (Ici 0) :=
  fun _ h => (hasDerivAt_reciprocal h).continuousAt.continuousWithinAt

theorem continuousOn_reciprocalSlope : ContinuousOn reciprocalSlope (Ici 0) := by
  have h : ContinuousOn (fun x : ℝ => (1+x)⁻¹) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun x hx => by
      have : 0 ≤ x := hx
      exact (by positivity : 1 + x ≠ 0))
  exact (h.pow 2).neg

theorem roundMollify_nonneg {F : Configuration N → ℝ} (hp : ∀ᵐ W ∂volume, 0 ≤ F W)
    (n : ℕ) (V : Configuration N) : 0 ≤ roundMollify n F V :=
  integral_nonneg_of_ae (hp.mono fun _ hw => mul_nonneg (roundBump_nonneg n _) hw)

end FengWangKac
