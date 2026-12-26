import FengWangKac.LandauDerivativeAnisotropicIntegral
import FengWangKac.LandauCoercivity

/-!
# Anisotropic estimates in Section 2.2

The cross-product expression for a direction is precisely the sum of
the radial and transverse squares with their different bracket weights.
The cubic estimate uses the bracket instead of the norm in the extra
denominator and hence applies even at zero velocity.
-/

noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

/-- Projection onto the span of the velocity. It vanishes at the origin. -/
def radialProjection (v p : Velocity) : Velocity := (⟪v, p⟫_ℝ / ‖v‖ ^ 2) • v

def transverseProjection (v p : Velocity) : Velocity := p - radialProjection v p

theorem landau_projection_identity (v p : Velocity) :
    (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 =
      ‖transverseProjection v p‖ ^ 2 / bracket v + ‖radialProjection v p‖ ^ 2 / bracket v ^ 3 := by
  have hb := bracket_pos v
  by_cases h : v = 0
  · simp [h, radialProjection, transverseProjection, bracket]
  have hn := norm_ne_zero_iff.mpr h
  rw [transverseProjection, radialProjection, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm p v, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, cross_norm_sq]
  field_simp
  rw [bracket_sq, real_inner_comm p v]
  ring

/-- Uniform estimates for one velocity density. The direction in a
quadratic form stays fixed when taking the spatial derivative. -/
structure LandauAnisotropicBounds (f : Velocity → ℝ) (C c : ℝ) : Prop where
  upper_pos : 0 < C
  lower_pos : 0 < c
  differentiable : ∀ p, Differentiable ℝ (fun x => landauQuadratic f x p)
  lower : ∀ v p, c * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3 ≤ landauQuadratic f v p
  upper : ∀ v p, landauQuadratic f v p ≤ C * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3
  directional : ∀ v e q, ‖e‖ = 1 →
    |fderiv ℝ (fun x => landauQuadratic f x e) v q| ≤
      C / bracket v ^ 3 * landauScale v e * ‖q‖
  radial_derivative : ∀ v e q, ‖e‖ = 1 → cross v e = 0 →
    |fderiv ℝ (fun x => landauQuadratic f x e) v q| ≤ C / bracket v ^ 3 * ‖q‖
  cubic : ∀ v p, |fderiv ℝ (fun x => landauQuadratic f x p) v p| ≤
    C / bracket v ^ 4 * ‖p‖ * (‖p‖ ^ 2 + ‖cross v p‖ ^ 2)

variable {f : Velocity → ℝ} {C c : ℝ}

namespace LandauAnisotropicBounds

theorem radial (h : LandauAnisotropicBounds f C c) (v e : Velocity)
    (he : ‖e‖ = 1) (hve : cross v e = 0) :
    c / bracket v ^ 3 ≤ landauQuadratic f v e ∧ landauQuadratic f v e ≤ C / bracket v ^ 3 := by
  simpa only [he, hve, norm_zero, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, mul_one]
    using And.intro (h.lower v e) (h.upper v e)

theorem projected (h : LandauAnisotropicBounds f C c) (v p : Velocity) :
    c * (‖transverseProjection v p‖ ^ 2 / bracket v + ‖radialProjection v p‖ ^ 2 / bracket v ^ 3) ≤
      landauQuadratic f v p ∧
    landauQuadratic f v p ≤ C * (‖transverseProjection v p‖ ^ 2 / bracket v +
      ‖radialProjection v p‖ ^ 2 / bracket v ^ 3) := by
  rw [← landau_projection_identity, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨h.lower v p, h.upper v p⟩

theorem cubic_projected (h : LandauAnisotropicBounds f C c) (v p : Velocity) (hv : v ≠ 0) :
    |fderiv ℝ (fun x => landauQuadratic f x p) v p| ≤ C * ‖p‖ / ‖v‖ *
      (‖transverseProjection v p‖ ^ 2 / bracket v + ‖radialProjection v p‖ ^ 2 / bracket v ^ 3) := by
  have hb := bracket_pos v
  have hC := h.upper_pos
  rw [← landau_projection_identity]
  apply (h.cubic v p).trans
  calc
    _ = C * ‖p‖ / bracket v * ((‖p‖ ^ 2 + ‖cross v p‖ ^ 2) / bracket v ^ 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (norm_pos_iff.mpr hv) (norm_le_bracket v)) (by positivity)

/-- The form of the cubic estimate used directly in the Bernstein
differential inequality. -/
theorem cubic_control (h : LandauAnisotropicBounds f C c) (v p : Velocity) :
    |fderiv ℝ (fun x => landauQuadratic f x p) v p| ≤
      C / c * (‖p‖ / bracket v) * landauQuadratic f v p := by
  have hb := bracket_pos v
  have hC := h.upper_pos
  have hc := h.lower_pos
  apply (h.cubic v p).trans
  convert mul_le_mul_of_nonneg_left (h.lower v p)
    (by positivity : 0 ≤ C / c * (‖p‖ / bracket v)) using 1
  field_simp

end LandauAnisotropicBounds

/-- All constants are fixed before the density is specified. Thus a
uniform Gaussian estimate and unit mass give uniform anisotropic bounds. -/
theorem landau_anisotropic_of_gaussian {A α : ℝ} (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) →
      (∫ w, f w) = 1 → (∀ᵐ w ∂volume, f w ≤ A * exp (-α * ‖w‖ ^ 2)) →
      LandauAnisotropicBounds f C c := by
  obtain ⟨c, hc, hlo⟩ := landau_anisotropic_lower ((gaussian_integrable_velocity hα).const_mul A)
    (fun _ => mul_nonneg hA.le (exp_pos _).le)
  let a₀ := 2 * (α / 3)
  let K₀ := A * exp (α / 3) / (α / 3)
  let a := 2 * (a₀ / 3)
  let K := K₀ * exp (a₀ / 3) / (a₀ / 3)
  have ha₀ : 0 < a₀ := by unfold a₀; positivity
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  have ha : 0 < a := by unfold a; positivity
  have hK : 0 < K := by unfold K; positivity
  have hm := fluxEnvelopeMass_nonneg ha
  let C := 96 * K * fluxEnvelopeMass a + 1
  have hC : 0 < C := by unfold C; positivity
  have hle : 96 * K * fluxEnvelopeMass a ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨C, hC, c, hc, ?_⟩
  intro f hf hm₁ hu
  have hi := Integrable.of_integral_ne_zero (hm₁.trans_ne one_ne_zero)
  have h₀ : FluxWeight f K₀ a₀ := by
    refine FluxWeight.of_gaussian hi.aestronglyMeasurable hA.le (by positivity) ?_
    filter_upwards [hu] with w hw
    rwa [Real.norm_of_nonneg (hf w), show 3 * (α / 3) = α by ring]
  have h : FluxWeight (fun w => f w * bracket w ^ 2) K a := h₀.with_second_moment
  refine ⟨hC, hc, fun p v => (h₀.landau_hasFDerivAt v p).differentiableAt,
    fun v p => hlo f hf hm₁ hu v p (h₀.landau_integrable v p), ?_, ?_, ?_, ?_⟩
  · intro v p
    have hb := bracket_pos v
    refine (le_abs_self _).trans ((landau_anisotropic_integral h v p).trans ?_)
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hs := mul_le_mul_of_nonneg_left (landauScale_sq v p)
      (show 0 ≤ 2 * K * fluxEnvelopeMass a by positivity)
    have hl : 16 * K * fluxEnvelopeMass a ≤ C := by
      linarith only [hle, mul_nonneg hK.le hm]
    linarith only [hs, mul_le_mul_of_nonneg_right hl
      (by positivity : 0 ≤ ‖p‖ ^ 2 + ‖cross v p‖ ^ 2)]
  · intro v e q he
    have hb := bracket_pos v
    have hs := landauScale_nonneg v e
    have hq := cross_le_product q e
    have hx := cross_le_product v e
    rw [he, mul_one] at hq hx
    have hl : landauScale v e ≤ 3 * bracket v := by
      rw [landauScale, he]
      linarith only [hx, bracket_ge_one v, norm_le_bracket v]
    have hmixed : landauMixedScale v e q ≤ 11 * bracket v * landauScale v e * ‖q‖ := by
      rw [landauMixedScale]
      linarith only [mul_le_mul_of_nonneg_left hq (mul_nonneg hb.le hs),
        mul_le_mul_of_nonneg_right hl (mul_nonneg hs (norm_nonneg q))]
    refine (landau_anisotropic_derivative_integral h₀ h v e q).trans
      ((mul_le_mul_of_nonneg_left hmixed (by positivity)).trans ?_)
    calc
      _ = 44 * K * fluxEnvelopeMass a / bracket v ^ 3 * landauScale v e * ‖q‖ := by
        field_simp
        ring
      _ ≤ _ := by
        have hl' : 44 * K * fluxEnvelopeMass a ≤ C := by
          linarith only [hle, mul_nonneg hK.le hm]
        gcongr
  · intro v e q he hve
    have hb := bracket_pos v
    apply (landau_radial_derivative_integral h₀ h v e q he hve).trans
    have hl : 64 * K * fluxEnvelopeMass a ≤ C := by
      linarith only [hle, mul_nonneg hK.le hm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by positivity))
      (norm_nonneg _)
  · intro v p
    apply (landau_cubic_integral h₀ h v p).trans
    gcongr

end FengWangKac
