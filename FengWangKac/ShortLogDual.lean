import FengWangKac.ShortFisherPointwise
import FengWangKac.ShortFisherCoefficients

/-!
# Testing the Landau logarithmic equation against a second law

The test score need not approximate the solution score. Polarization
retains half the positive quadratic form of the solution and charges
only a quadratic cost for the test score.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.ShortLog

variable {f : Velocity → ℝ} {G H K a c C : ℝ}

theorem meanFlux_dual (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (v q : Velocity) :
    ⟪q,meanFlux f v⟫_ℝ =
      landauBilinear f v q (logGradient f v) + 2*coulombMoment f v q := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let p := logGradient f v
  have he : (∑ i, ⟪p,e i⟫_ℝ * landauBilinear f v q (e i)) =
      landauBilinear f v q p := by
    have hi (i) := (hw.bilinear_integrable v q (e i)).const_mul ⟪p,e i⟫_ℝ
    simp only [landauBilinear, ← integral_const_mul]
    rw [← integral_finset_sum _ (fun i _ => hi i)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [← mul_assoc, ← sum_mul, ← coulomb_basis e]
  have hc : LogCurvature f H := ⟨hb.hessian_nonneg,hb.diff,hb.hessian⟩
  rw [hc.meanFlux_component hw e,sum_sub_distrib,he]
  simp only [e,EuclideanSpace.basisFun_apply]
  rw [hw.coulomb_score_trace hd hp (mul_nonneg hb.gradient_nonneg hw.nonneg)
    (hw.gaussian_derivative hd hp hb.gradient_nonneg hb.gradient) v q]
  ring

private theorem polarized (hw : FluxWeight f K a) (v p q : Velocity) :
    landauBilinear f v (p-q) p =
      (landauQuadratic f v p + landauQuadratic f v (p-q) - landauQuadratic f v q) / 2 := by
  have he : landauBilinear f v (p-q) p =
      landauQuadratic f v p - landauBilinear f v q p := by
    unfold landauBilinear landauQuadratic
    simp only [inner_sub_left,sub_mul]
    rw [integral_sub (hw.landau_integrable _ _) (hw.bilinear_integrable _ _ _)]
  have hq : landauBilinear f v (-q) p = -landauBilinear f v q p := by
    simp only [landauBilinear,inner_neg_left,neg_mul,integral_neg]
  have hh : landauQuadratic f v (-q) = landauQuadratic f v q := by
    unfold landauQuadratic
    apply integral_congr_ae
    filter_upwards with w
    obtain ⟨A,hA⟩ := coulomb_linearMap_apply (v-w)
    simp only [← hA, map_neg,inner_neg_left,inner_neg_right,neg_neg]
  rw [hw.bilinear_polarization,hh,neg_add_eq_sub] at hq
  linarith only [he,hq]

def charge (C c D : ℝ) := 1 + C / 2 + D ^ 2 + 8 * D ^ 2 / c + 2 / c

theorem charge_pos (hC : 0 ≤ C) (hc : 0 < c) (D : ℝ) : 0 < charge C c D := by
  unfold charge
  positivity

private theorem absorb {x y r D : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hc : 0 < c) :
    c / 4 * (x ^ 2 / r) - charge C c D * (r * (1+y^2)) ≤
      (c / r * x^2 - C * y^2) / 2 - 2 * (x+y) * D - y*x := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have h₁ : 2 * D * x ≤ c / (8*r) * x^2 + 8 * D^2 / c * r := by
    field_simp
    linarith only [sq_nonneg (c*x - 8*D*r)]
  have h₂ : y*x ≤ c / (8*r) * x^2 + 2 / c * (r*y^2) := by
    field_simp
    linarith only [sq_nonneg (c*x - 4*r*y)]
  have h₃ : 2 * D * y ≤ D^2 + y^2 := by linarith only [sq_nonneg (D-y)]
  have h₄ : (1+C/2)*y^2+D^2 ≤ (1+C/2)*(r*y^2)+D^2*r :=
    add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hr)
      (by positivity)) (le_mul_of_one_le_right (sq_nonneg _) hr)
  have h₅ : 0 ≤ (1+C/2)*r + D^2*r*y^2 + 8*D^2/c*r*y^2 + 2/c*r := by positivity
  unfold charge
  simp only [div_eq_mul_inv,mul_inv_rev] at *
  norm_num at *
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem dual_lower (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (hC : 0 ≤ C) (hc : 0 < c)
    (ha : Moment.Coefficients f C c) (v p : Velocity) {b : ℝ} (h : |b| ≤ 1) :
    c/4 * (‖logGradient f v‖ ^ 2 / bracket v ^ 4) -
      charge C c (4 * K * fluxEnvelopeMass a) * (bracket v ^ 4 * (1+‖p‖^2)) ≤
      ⟪logGradient f v - p,meanFlux f v⟫_ℝ - b * ⟪p,logGradient f v⟫_ℝ := by
  let q := logGradient f v
  let D := 4 * K * fluxEnvelopeMass a
  have hv := bracket_ge_one v
  have hr := one_le_pow₀ (n := 4) hv
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) hw.nonneg)
    (fluxEnvelopeMass_nonneg hw.pos)
  have h₁ : c / bracket v ^ 4 * ‖q‖^2 ≤ landauQuadratic f v q := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (ha.lower v q)
    exact div_le_div_of_nonneg_left hc.le (pow_pos (bracket_pos _) _)
      (pow_le_pow_right₀ hv (by decide))
  have h₂ : 0 ≤ landauQuadratic f v (q-p) := by
    have := bracket_pos v
    exact le_trans (by positivity) (ha.lower v (q-p))
  have h₃ : -((‖q‖ + ‖p‖)*D) ≤ coulombMoment f v (q-p) := by
    apply neg_le.mp
    exact (neg_le_abs _).trans ((hw.coulombMoment_bound v (q-p)).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hD))
  have h₄ : b * ⟪p,q⟫_ℝ ≤ ‖p‖ * ‖q‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (abs_real_inner_le_norm _ _)
  rw [meanFlux_dual hd hp hb hw,polarized hw]
  refine le_trans (absorb hr hC hc) ?_
  change _ ≤ (landauQuadratic f v q + landauQuadratic f v (q-p) -
    landauQuadratic f v p) / 2 + 2*coulombMoment f v (q-p) - b * ⟪p,q⟫_ℝ
  dsimp only [q,D] at *
  linarith only [h₁,h₂,h₃,h₄,ha.upper v p]

end FengWangKac.ShortLog
