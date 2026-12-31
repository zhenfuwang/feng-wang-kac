import FengWangKac.BoltzmannHSLzAverage

/-! # Localized angular Fisher information from the center dissipation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def angularConstant (l ν₀ : ℝ) :=
  1024 * (4*polarConstant l ν₀ + 12*π) * 256 / π

theorem angularConstant_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < angularConstant l ν₀ := by
  have hp := polarConstant_pos hl ν₀
  unfold angularConstant
  positivity

theorem scale_bounds (hl : 0 < l) (hd : 0 < δ) (ν₀ : ℝ) :
    1024 * (4 * (polarConstant l ν₀ * δ^2 * δ^ν₀)) ≤
      π/256 * δ^2 * angularConstant l ν₀ * δ^ν₀ ∧
    1024 * (12 * π * δ^2) ≤ π/256 * δ^2 * angularConstant l ν₀ := by
  have hp := polarConstant_pos hl ν₀
  have he : π/256 * δ^2 * angularConstant l ν₀ =
      1024 * (4*polarConstant l ν₀ + 12*π) * δ^2 := by
    unfold angularConstant
    field_simp
  rw [he]
  constructor
  · linarith only [show 0 ≤ π*δ^2*δ^ν₀ by positivity]
  linarith only [show 0 ≤ polarConstant l ν₀ * δ^2 by positivity]

theorem cancel_scale {X Y : ℝ≥0∞} (ha : 0 < a)
    (h : ENNReal.ofReal a * X ≤ ENNReal.ofReal a * Y) : X ≤ Y := by
  have hn := (ENNReal.ofReal_pos.mpr ha).ne'
  have hh := mul_le_mul_left' h (ENNReal.ofReal a)⁻¹
  rwa [ENNReal.inv_mul_cancel_left hn ENNReal.ofReal_ne_top,
    ENNReal.inv_mul_cancel_left hn ENNReal.ofReal_ne_top] at hh

theorem scale {X Y Z : ℝ≥0∞} (hl : 0 < l) (hd : 0 < δ) (ν₀ : ℝ)
    (h : ENNReal.ofReal (π/256 * δ^2) * X ≤ ENNReal.ofReal 1024 *
      (ENNReal.ofReal 4 * (ENNReal.ofReal (polarConstant l ν₀ * δ^2 * δ^ν₀) * Y) +
        ENNReal.ofReal (12*π * δ^2) * Z)) :
    X ≤ ENNReal.ofReal (angularConstant l ν₀) * (ENNReal.ofReal (δ^ν₀) * Y + Z) := by
  obtain ⟨h₁,h₂⟩ := scale_bounds hl hd ν₀
  refine cancel_scale (by positivity : 0 < π/256 * δ^2) (h.trans ?_)
  rw [mul_add,mul_add,mul_add]
  apply add_le_add
  · simp only [← mul_assoc]
    refine mul_le_mul_right' ?_ _
    have he := ENNReal.ofReal_le_ofReal h₁
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1024),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_mul (mul_nonneg (by positivity) (angularConstant_pos hl ν₀).le),
      ENNReal.ofReal_mul (by positivity : 0 ≤ π/256 * δ^2),← mul_assoc] at he
    exact he
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_right' ?_ _
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1024),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ π/256 * δ^2)]
  exact ENNReal.ofReal_le_ofReal h₂

theorem integrate_caps (hf : LogSlice f c C a A L) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (S : Shell) (v₀ : Velocity) :
    (∫⁻ d, onCap (δ/2) (lift (target f S v₀ δ)) d ∂surface) ≤ ENNReal.ofReal 1024 *
      (ENNReal.ofReal 4 * (∫⁻ d, onCap δ (sectionAt (Center.cost f) S) d ∂surface) +
        ∫⁻ d, onCap δ (lift (rest f S v₀ δ)) d ∂surface) := by
  have hr := onCap_meas (lift_meas (rest_meas hf S v₀ δ)) δ
  rw [← lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (restricted hf hd.1 (by linarith [hd.2]) S v₀)

/-- On every collision shell, the angular score of the first particle in a
velocity ball is controlled by the center dissipation and errors localized in
the ball enlarged by one collision displacement. The constant is independent
of the shell, the angular scale, and the regularity constants of the slice. -/
theorem angular (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
      ∀ δ ∈ Ioc (0:ℝ) (1/4), ∀ S : Shell, ∀ v₀ : Velocity,
      (∫⁻ e, ENNReal.ofReal (target f S v₀ δ e) ∂surface) ≤
      ENNReal.ofReal K * (ENNReal.ofReal (δ^ν₀) * Fisher.circle b (sectionAt (Center.cost f) S)
        + ∫⁻ e, ENNReal.ofReal (rest f S v₀ δ e) ∂surface) := by
  refine ⟨_,angularConstant_pos hb.lower_pos ν₀,?_⟩
  intro c C a A L f hf δ hd S v₀
  refine scale hb.lower_pos hd.1 ν₀ ((area_lower (target_meas hf S v₀ δ) hd).trans
    ((integrate_caps hf hd S v₀).trans ?_))
  exact mul_le_mul_left' (add_le_add
    (mul_le_mul_left' (average_upper hb (center_meas hf S) hd) _)
    (area_upper (rest_meas hf S v₀ δ) hd)) _

end Fisher.LocalCap
end FengWangKac.Boltzmann
