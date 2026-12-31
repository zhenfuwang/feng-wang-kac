import FengWangKac.BoltzmannHSEmRestricted

/-! # A two-radius Fisher bound on every collision shell -/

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


namespace Two

theorem integrate_caps (hf : LogSlice f c C a A L) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (S : Shell) (v₀ : Velocity) :
    (∫⁻ d, onCap (δ/2) (lift (target f S v₀ (δ^2))) d ∂surface) ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 * (∫⁻ d, onCap δ (sectionAt (Center.cost f) S) d ∂surface) +
        ∫⁻ d, onCap δ (lift (twoRest f S v₀ δ)) d ∂surface) := by
  have hr := onCap_meas (lift_meas (rest_meas hf S v₀ δ)) δ
  rw [← lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (restricted hf hd.1 (by linarith [hd.2]) S v₀)

theorem rescale {X Y Z : ℝ≥0∞} (hl : 0 < l) (hd : 0 < δ) (ν₀ : ℝ)
    (h : ENNReal.ofReal (π/256 * δ^2) * X ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 * (ENNReal.ofReal (polarConstant l ν₀ * δ^2 * δ^ν₀) * Y) +
        ENNReal.ofReal (12*π * δ^2) * Z)) :
    X ≤ ENNReal.ofReal (8192 * angularConstant l ν₀) * (ENNReal.ofReal (δ^ν₀) * Y + Z) := by
  refine le_trans (scale (Y := ENNReal.ofReal 8192 * Y) (Z := ENNReal.ofReal 8192 * Z)
    hl hd ν₀ ?_) (le_of_eq ?_)
  · refine h.trans_eq ?_
    rw [show (8388608 : ℝ) = 1024 * 8192 by norm_num,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1024)]
    ring
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8192)]
  ring

end Two

/-- Radius δ² for the observed particles and radius δ for the angular
comparison. Only the δ²-ball pays an inverse power of δ in the error. -/
theorem two_angular (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), TwoCapBound b ν₀ K := by
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 8192) (angularConstant_pos hb.lower_pos ν₀),?_⟩
  intro c C a A L f hf δ hd S v₀
  refine Two.rescale hb.lower_pos hd.1 ν₀ ((area_lower (target_meas hf S v₀ (δ^2)) hd).trans
    ((Two.integrate_caps hf hd S v₀).trans ?_))
  exact mul_le_mul_left' (add_le_add
    (mul_le_mul_left' (average_upper hb (center_meas hf S) hd) _)
    (area_upper (Two.rest_meas hf S v₀ δ) hd)) _

end Fisher.LocalCap
end FengWangKac.Boltzmann
