import FengWangKac.BoltzmannWeightedCapLocal

/-! # Averaged cap estimates at centers of large velocity -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

theorem restricted (hf : LogSlice f c C a A L) (ht : 0 < t) (hd : 0 < δ) (hu : s ≤ δ)
    (S : Shell) (v₀ : Velocity) (d : Direction)
    (hρ : 0 ≤ ρ) (hq : ∀ d, (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ) →
      1 ≤ ρ * PowerWeight.weight j₀ (atDirection S d).1) :
    onCap (δ/2) (lift (target f S v₀ s)) d ≤ ENNReal.ofReal 8388608 * (ENNReal.ofReal 4 *
        (ENNReal.ofReal 4 * onCap δ (sectionAt (scaled j₀ ρ f) S) d +
        onCap δ (lift (rest f S v₀ s t δ)) d)) := by
  by_cases hx : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)
  · exact (lifted (s := s) hf ht hd S d v₀ (reference j₀ f (atDirection S d))).trans
      (mul_le_mul_left' (split j₀ hf hρ (hq d hx) ht hd hx) _)
  have hz : onCap (δ/2) (lift (target f S v₀ s)) d = 0 := by
    unfold onCap lift
    refine (lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_mem
      (HSL.cap_meas d (δ/2))).mono fun e he => ?_)).trans lintegral_zero
    exact (congrArg ENNReal.ofReal (vanish (f := f) hx hd hu he)).trans ENNReal.ofReal_zero
  rw [hz]
  exact zero_le _

theorem integrate_caps (hf : LogSlice f c C a A L) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < t) (hs : s ≤ δ) (S : Shell) (v₀ : Velocity)
    (hρ : 0 ≤ ρ) (hq : ∀ d, (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ) →
      1 ≤ ρ * PowerWeight.weight j₀ (atDirection S d).1) :
    (∫⁻ d, onCap (δ/2) (lift (target f S v₀ s)) d ∂surface) ≤ ENNReal.ofReal 8388608 * (ENNReal.ofReal 4 *
      (ENNReal.ofReal 4 * (∫⁻ d, onCap δ (sectionAt (scaled j₀ ρ f) S) d ∂surface) +
        ∫⁻ d, onCap δ (lift (rest f S v₀ s t δ)) d ∂surface)) := by
  have hr := onCap_meas (lift_meas (rest_meas hf S v₀ s t δ)) δ
  rw [← lintegral_const_mul' (ENNReal.ofReal 4) _ ENNReal.ofReal_ne_top,
    ← lintegral_add_right _ hr,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun d => restricted j₀ hf ht hd.1 hs S v₀ d hρ hq

theorem rescale {X Y Z : ℝ≥0∞} (hl : 0 < l) (hd : 0 < δ) (ν₀ : ℝ)
    (h : ENNReal.ofReal (π/256 * δ^2) * X ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 *
        (ENNReal.ofReal 4 * (ENNReal.ofReal (polarConstant l ν₀ * δ^2 * δ^ν₀) * Y) +
          ENNReal.ofReal (12*π * δ^2) * Z))) :
    X ≤ ENNReal.ofReal (4 * (8192 * angularConstant l ν₀)) *
      (ENNReal.ofReal (δ^ν₀) * Y + Z) := by
  refine le_trans (Two.rescale (Y := ENNReal.ofReal 4 * Y) (Z := ENNReal.ofReal 4 * Z)
    hl hd ν₀ ?_) (le_of_eq ?_)
  · exact h.trans_eq (by ring)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  ring

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
