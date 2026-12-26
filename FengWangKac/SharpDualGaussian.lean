import FengWangKac.SharpGeometrySingle
import FengWangKac.FluxEnvelope

/-!
# Polynomial factors in the Gaussian upper envelope
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux

variable {l H : ℝ} {f : Velocity → ℝ} {r : ℕ}

def polynomialCost (l H : ℝ) (r : ℕ) :=
  ((r:ℝ)/(l/2)) ^ r * H * exp (l/2)

theorem polynomialCost_pos (hl : 0 < l) (hH : 0 < H) (hr : 0 < r) :
    0 < polynomialCost l H r := by unfold polynomialCost; positivity

theorem polynomial_gaussian (hl : 0 < l) (hH : 0 < H) (hr : 0 < r)
    (w : Velocity) {y : ℝ} (hy : y ≤ H * exp (-l*‖w‖^2)) :
    bracket w ^ r * y ≤ polynomialCost l H r * exp (-(l/2)*‖w‖^2) := by
  let x := l/2 * bracket w ^ 2 / r
  have he : bracket w ≤ (r:ℝ)/(l/2) * exp x := by
    refine (le_self_pow₀ (bracket_ge_one w) (by decide : 2 ≠ 0)).trans ?_
    calc
      _ = (r:ℝ)/(l/2) * x := by unfold x; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (by positivity)
  have hp := pow_le_pow_left₀ (bracket_pos _).le he r
  rw [mul_pow,← exp_nat_mul,show (r:ℝ)*x = l/2 * bracket w ^ 2 by unfold x; field_simp] at hp
  refine (mul_le_mul_of_nonneg_left hy (pow_nonneg (bracket_pos w).le r)).trans
    ((mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ H * exp (-l*‖w‖^2))).trans_eq ?_)
  unfold polynomialCost
  rw [bracket_sq]
  calc
    _ = ((r:ℝ)/(l/2)) ^ r * H * (exp (l/2 * (1+‖w‖^2)) * exp (-l * ‖w‖^2)) := by ring
    _ = _ := by
      rw [mul_assoc _ (exp (l/2)),← exp_add,← exp_add]
      ring_nf

theorem density_comparison (hf : GaussianProfile l H f) {g h : Velocity → ℝ}
    (hm : Measurable g) (hp : ∀ w, 0 ≤ g w) (hi : Integrable h)
    (he : ∀ᵐ w ∂volume, g w * f w ≤ h w) :
    (∫ w, g w ∂(hf.toPositiveDensity.law : Measure Velocity)) ≤ ∫ w, h w := by
  rw [PositiveDensity.integral_law]
  refine integral_mono_ae (hi.mono' (hm.aestronglyMeasurable.mul hf.toPositiveDensity.integrable.aestronglyMeasurable)
    ?_) hi he
  filter_upwards [he] with w hw
  rwa [Real.norm_of_nonneg (mul_nonneg (hp w) (hf.pos w).le)]

end FengWangKac.Sharp.DualFlux
