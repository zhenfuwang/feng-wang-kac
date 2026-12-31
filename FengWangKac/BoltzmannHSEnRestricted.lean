import FengWangKac.BoltzmannHSEnLocalized

/-! # Averaging the nested caps -/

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

open Two (target_int target_nonneg)
theorem lifted (hf : LogSlice f c C a A L) (ht : 0 < t) (hd : 0 < δ)
    (S : Shell) (d : Direction) (v₀ : Velocity) (Z : Velocity) :
    onCap (δ/2) (lift (target f S v₀ s)) d ≤
      ENNReal.ofReal 8388608 * onCap δ (lift (charge f S Z v₀ s t δ)) d := by
  have hi := ENNReal.ofReal_le_ofReal (bound (s := s) hf ht hd S d Z v₀)
  rw [ofReal_integral_eq_lintegral_ofReal (target_int hf S v₀ s).integrableOn
    (ae_of_all _ (target_nonneg hf.density _ _ _)),ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal (charge_int hf S Z v₀ s t δ).integrableOn
      (ae_of_all _ (charge_nonneg hf.density _ _ _ ht hd))] at hi
  exact hi

theorem split (hf : LogSlice f c C a A L)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)) :
    onCap δ (lift (charge f S (parallel f (atDirection S d)) v₀ s t δ)) d ≤
      ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
      onCap δ (lift (rest f S v₀ s t δ)) d := by
  have hr : Measurable (fun e => ENNReal.ofReal (lift (rest f S v₀ s t δ) (e,d))) :=
    (rest_meas hf S v₀ s t δ).ennreal_ofReal
  unfold onCap
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hr]
  refine lintegral_mono_ae ((ae_restrict_mem (HSL.cap_meas d δ)).mono fun e he => ?_)
  refine (ENNReal.ofReal_le_ofReal (local_charge (t := t) (s := s) hf.density hd he)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact ENNReal.ofReal_add_le

theorem restricted (hf : LogSlice f c C a A L) (ht : 0 < t) (hd : 0 < δ) (hu : s ≤ δ)
    (S : Shell) (v₀ : Velocity) (d : Direction) :
    onCap (δ/2) (lift (target f S v₀ s)) d ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
        onCap δ (lift (rest f S v₀ s t δ)) d) := by
  by_cases hx : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)
  · exact (lifted (s := s) hf ht hd S d v₀ (parallel f (atDirection S d))).trans
      (mul_le_mul_left' (split hf hx) _)
  have hz : onCap (δ/2) (lift (target f S v₀ s)) d = 0 := by
    unfold onCap lift
    refine (lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_mem
      (HSL.cap_meas d (δ/2))).mono fun e he => ?_)).trans lintegral_zero
    exact (congrArg ENNReal.ofReal (vanish (f := f) hx hd hu he)).trans ENNReal.ofReal_zero
  rw [hz]
  exact zero_le _

end Nested
end Fisher.LocalCap
end FengWangKac.Boltzmann
