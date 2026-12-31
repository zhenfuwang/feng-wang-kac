import FengWangKac.BoltzmannHSUajSecant

/-! # A uniform truncation inequality for intermediate velocity norms -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

theorem lower_rpow (hp : 1 ≤ p) (hpq : p ≤ q) (hx : 0 ≤ x) :
    x^p ≤ x+x^q := by
  rcases hx.eq_or_lt with hh|hh
  · rw [← hh,Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  rcases le_total x 1 with hx'|hx'
  · exact (Real.rpow_le_self_of_le_one hx hx' hp).trans (le_add_of_nonneg_right (by positivity))
  exact (Real.rpow_le_rpow_of_exponent_le hx' hpq).trans (le_add_of_nonneg_left hx)

theorem lp_class (hp : 1 ≤ p) (hpq : p ≤ q) (hi : Integrable f)
    (hj : Integrable (fun v => |f v| ^ q)) :
    MemLp f (ENNReal.ofReal p) := by
  have hp' : 0 < p := by linarith
  rw [← integrable_norm_rpow_iff hi.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp'.le]
  refine (hi.abs.add hj).mono'
    ((hi.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_eq_abs]
  exact lower_rpow hp hpq (abs_nonneg _)

theorem threshold (hp : 1 ≤ p) (hpq : p < q) (hR : 0 < R) (hx : 0 ≤ x) :
    x^p ≤ R^(p-1)*x + R^(p-q)*x^q := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by linarith : p ≠ 0)]
    positivity
  rcases le_total x R with ht|ht
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hh := Real.rpow_le_rpow hx ht (sub_nonneg.mpr hp)
    exact (show x^p = x^(p-1)*x by
      rw [show p-1 = p+(-1) by ring,Real.rpow_add h,Real.rpow_neg_one]
      field_simp).trans_le (mul_le_mul_of_nonneg_right hh hx)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hh := Real.rpow_le_rpow_of_nonpos hR ht (sub_nonpos.mpr hpq.le)
  exact (show x^p = x^(p-q)*x^q by rw [← Real.rpow_add h,sub_add_cancel]).trans_le
    (mul_le_mul_of_nonneg_right hh (by positivity))

theorem difference_estimate (hp : 1 ≤ p) (hpq : p < q) (hR : 0 < R) (x y : ℝ) :
    |x-y|^p ≤ R^(p-1)*|x-y| + R^(p-q)*2^q*(|x|^q+|y|^q) := by
  refine (threshold hp hpq hR (abs_nonneg _)).trans ?_
  rw [mul_assoc (R^_)]
  have hq : 0 ≤ q := by linarith
  have ht : |x-y| ≤ 2*max |x| |y| := (abs_sub _ _).trans
    (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hx : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  have hh := Real.rpow_le_rpow (abs_nonneg _) ht hq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx] at hh
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hh.trans ?_) (by positivity))
  gcongr
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem below_bound (hp : 1 ≤ p) (hpq : p < q) (hR : 0 < R)
    (hf : Integrable f) (hg : Integrable g)
    (hh : Expected volume (fun v => |f v| ^ q) K)
    (hj : Expected volume (fun v => |g v| ^ q) K) :
    Expected volume (fun v => |f v - g v| ^ p)
      (R^(p-1)*velocityL1 f g + R^(p-q)*2^q*(K+K)) := by
  have hd : Expected volume (fun v => |f v - g v|) (velocityL1 f g) :=
    ⟨(hf.sub hg).abs,le_rfl⟩
  have he := (hd.scale (Real.rpow_nonneg hR.le (p-1))).add ((hh.add hj).scale
    (by positivity : 0 ≤ R^(p-q)*2^q))
  refine ⟨he.integrable.mono'
    (((hf.sub hg).abs.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable)
    (ae_of_all _ fun v => ?_),?_⟩
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact difference_estimate hp hpq hR _ _
  · have hi := (lp_class hp hpq.le hf hh.integrable).sub (lp_class hp hpq.le hg hj.integrable)
    have hp' : 0 < p := by linarith
    have h₁ := hi.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hp'.le,Real.norm_eq_abs,Pi.sub_apply] at h₁
    exact (integral_mono h₁ he.integrable (fun v => difference_estimate hp hpq hR _ _)).trans he.le

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
