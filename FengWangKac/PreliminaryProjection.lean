import FengWangKac.LandauDerivativeAnisotropic
import FengWangKac.PreliminaryKernel
import FengWangKac.MomentCoefficientLower

/-!
# Radial and transverse forms of the anisotropic bound

The radial projection is zero at the origin. The combined form there
is the identity, independently of the convention for the radial line.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace FengWangKac

/-- One common constant for the last three estimates of Lemma 2.1. -/
structure PreliminaryBounds (C : ℝ) (f : Velocity → ℝ) : Prop where
  density : ∀ v, f v ≤ C
  upper : ∀ v p, |landauQuadratic f v p| ≤ C / bracket v * ‖p‖ ^ 2
  differentiable : ∀ v p, DifferentiableAt ℝ (fun x => landauQuadratic f x p) v
  derivative : ∀ v p,
    ‖fderiv ℝ (fun x => landauQuadratic f x p) v‖ ≤ C / bracket v ^ 2 * ‖p‖ ^ 2
  lower : ∀ v p,
    C⁻¹ * (‖transverseProjection v p‖ ^ 2 / bracket v + ‖radialProjection v p‖ ^ 2 / bracket v ^ 3)
      ≤ landauQuadratic f v p

theorem preliminary_bounds {K M : ℝ} (hK : 0 < K) (hM : 0 < M) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ w, 0 ≤ f w) → (∫ w, f w) = 1 →
      (∀ w, f w ≤ K) → Integrable (fun w => bracket w ^ 14 * f w) →
      (∫ w, bracket w ^ 14 * f w) ≤ M → PreliminaryBounds C f := by
  obtain ⟨A,hA,ha⟩ := preliminary_kernel hK hM
  obtain ⟨c,hc,hl⟩ := MomentCoefficient.lower K M (by decide : (14:ℕ) ≠ 0)
  let C := max K (max A c⁻¹)
  have hKC : K ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hcC : C⁻¹ ≤ c := (inv_le_comm₀ (hK.trans_le hKC) hc).mpr
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hK.trans_le hKC,?_⟩
  intro f hn hf hbound hi hm
  have hu := ha f hn hf hbound hi hm
  refine ⟨fun v => (hbound v).trans hKC,?_,fun v p => (hu v p).2.1,?_,?_⟩
  · exact fun v p => (hu v p).1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hAC (bracket_pos v).le) (sq_nonneg _))
  · exact fun v p => (hu v p).2.2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hAC (sq_nonneg _)) (sq_nonneg _))
  · intro v p
    have hint := Integrable.of_integral_ne_zero (hf.trans_ne one_ne_zero)
    rw [← landau_projection_identity,← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcC
      (add_nonneg (sq_nonneg _) (sq_nonneg _))) (pow_nonneg (bracket_pos _).le _)).trans
      (hl f hn hf hbound hi hm v p (MomentCoefficient.kernel_integrable hK.le hint hn hbound v p))

end FengWangKac
