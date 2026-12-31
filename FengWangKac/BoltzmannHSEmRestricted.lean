import FengWangKac.BoltzmannHSEmLocalized

/-! # A localized two-radius estimate in extended nonnegative integrals -/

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

theorem lifted (hf : LogSlice f c C a A L) (hd : 0 < δ)
    (S : Shell) (d : Direction) (v₀ : Velocity) (Z : Velocity) :
    onCap (δ/2) (lift (target f S v₀ (δ^2))) d ≤
      ENNReal.ofReal 8388608 * onCap δ (lift (charge f S Z v₀ δ)) d := by
  have hi := ENNReal.ofReal_le_ofReal (bound hf hd S d Z v₀)
  rw [ofReal_integral_eq_lintegral_ofReal (target_int hf S v₀ (δ^2)).integrableOn
    (ae_of_all _ (target_nonneg hf.density _ _ _)),ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal (charge_int hf S Z v₀ δ).integrableOn
      (ae_of_all _ (charge_nonneg hf.density _ _ _ hd))] at hi
  exact hi

theorem split (hf : LogSlice f c C a A L)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)) :
    onCap δ (lift (charge f S (parallel f (atDirection S d)) v₀ δ)) d ≤
      ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
      onCap δ (lift (twoRest f S v₀ δ)) d := by
  have hr : Measurable (fun e => ENNReal.ofReal (lift (twoRest f S v₀ δ) (e,d))) :=
    (rest_meas hf S v₀ δ).ennreal_ofReal
  unfold onCap
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hr]
  refine lintegral_mono_ae ((ae_restrict_mem (HSL.cap_meas d δ)).mono fun e he => ?_)
  refine (ENNReal.ofReal_le_ofReal (local_charge hf.density hd he)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact ENNReal.ofReal_add_le

theorem restricted (hf : LogSlice f c C a A L) (hd : 0 < δ) (hu : δ ≤ 1)
    (S : Shell) (v₀ : Velocity) (d : Direction) :
    onCap (δ/2) (lift (target f S v₀ (δ^2))) d ≤ ENNReal.ofReal 8388608 *
      (ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
        onCap δ (lift (twoRest f S v₀ δ)) d) := by
  by_cases hx : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)
  · exact (lifted hf hd S d v₀ (parallel f (atDirection S d))).trans
      (mul_le_mul_left' (split hf hx) _)
  have hz : onCap (δ/2) (lift (target f S v₀ (δ^2))) d = 0 := by
    unfold onCap lift
    refine (lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_mem
      (HSL.cap_meas d (δ/2))).mono fun e he => ?_)).trans lintegral_zero
    exact (congrArg ENNReal.ofReal (vanish (f := f) hx hd hu he)).trans ENNReal.ofReal_zero
  rw [hz]
  exact zero_le _

end Two
end Fisher.LocalCap
end FengWangKac.Boltzmann
