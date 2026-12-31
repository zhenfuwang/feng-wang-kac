import FengWangKac.BoltzmannHSEnRestricted

/-! # A sharp two-radius estimate on every shell -/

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


namespace Nested
variable {H J G P Q V W' I j k ι : ℝ}

theorem integrate_caps (hf : LogSlice f c C a A L) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < t) (hs : s ≤ δ) (S : Shell) (v₀ : Velocity) :
    (∫⁻ d, onCap (δ/2) (lift (target f S v₀ s)) d ∂surface) ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 * (∫⁻ d, onCap δ (sectionAt (Center.cost f) S) d ∂surface) +
        ∫⁻ d, onCap δ (lift (rest f S v₀ s t δ)) d ∂surface) := by
  have hr := onCap_meas (lift_meas (rest_meas hf S v₀ s t δ)) δ
  rw [← lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (restricted hf ht hd.1 hs S v₀)


theorem angular (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ K > (0:ℝ), CapEstimate b ν₀ K := by
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 8192) (angularConstant_pos hb.lower_pos ν₀),?_⟩
  intro c C a A L f hf δ hd s t hs ht S v₀
  refine Two.rescale hb.lower_pos hd.1 ν₀ ((area_lower (target_meas hf S v₀ s) hd).trans
    ((integrate_caps hf hd ht hs S v₀).trans ?_))
  exact mul_le_mul_left' (add_le_add
    (mul_le_mul_left' (average_upper hb (center_meas hf S) hd) _)
    (area_upper (rest_meas hf S v₀ s t δ) hd)) _

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
