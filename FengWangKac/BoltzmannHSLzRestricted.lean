import FengWangKac.BoltzmannHSLzLocalized

/-! # One angular slice of the localized estimate in extended nonnegative form -/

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


def onCap (r : ℝ) (G : Directions → ℝ) (d : Direction) :=
  ∫⁻ e in HSL.cap d r, ENNReal.ofReal (G (e,d)) ∂surface

def lift (G : Direction → ℝ) (p : Directions) := G p.1

theorem lift_meas {G : Direction → ℝ} (hG : Measurable G) : Measurable (lift G) :=
  hG.comp measurable_fst

theorem onCap_bound (hf : LogSlice f c C a A L) (hd : 0 < δ) (hu : δ ≤ 1)
    (S : Shell) (d : Direction) (v₀ : Velocity) (Z : Velocity) :
    onCap (δ/2) (lift (target f S v₀ δ)) d ≤
      ENNReal.ofReal 1024 * onCap δ (lift (cost f S Z δ)) d := by
  have hi := ENNReal.ofReal_le_ofReal (cap_bound hf hd hu S d Z)
  rw [ofReal_integral_eq_lintegral_ofReal (compact_int (rawTarget_cont hf S)).integrableOn
    (ae_of_all _ (rawTarget_nonneg hf.density _)),ENNReal.ofReal_mul (by norm_num),
    ofReal_integral_eq_lintegral_ofReal (compact_int (cost_cont hf S Z δ)).integrableOn
      (ae_of_all _ (cost_nonneg hf.density _ _ _))] at hi
  refine le_trans ?_ hi
  unfold onCap lift
  apply lintegral_mono
  intro e
  apply ENNReal.ofReal_le_ofReal
  by_cases he : e ∈ {e | (atDirection S e).1 ∈ closedBall v₀ δ}
  · rw [target,indicator_of_mem he]
  rw [target,indicator_of_notMem he]
  exact rawTarget_nonneg hf.density S e

theorem cost_split (hf : LogSlice f c C a A L)
    {d : Direction} (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)) :
    onCap δ (lift (cost f S (parallel f (atDirection S d)) δ)) d ≤
      ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
      onCap δ (lift (rest f S v₀ δ)) d := by
  have hr : Measurable (fun e => ENNReal.ofReal (lift (rest f S v₀ δ) (e,d))) :=
    (rest_meas hf S v₀ δ).ennreal_ofReal
  unfold onCap
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hr]
  refine lintegral_mono_ae ((ae_restrict_mem (HSL.cap_meas d δ)).mono fun e he => ?_)
  refine (ENNReal.ofReal_le_ofReal (cost_local hf.density hd he)).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact ENNReal.ofReal_add_le

theorem restricted (hf : LogSlice f c C a A L) (hd : 0 < δ) (hu : δ ≤ 1)
    (S : Shell) (v₀ : Velocity) (d : Direction) :
    onCap (δ/2) (lift (target f S v₀ δ)) d ≤ ENNReal.ofReal 1024 *
      (ENNReal.ofReal 4 * onCap δ (sectionAt (Center.cost f) S) d +
        onCap δ (lift (rest f S v₀ δ)) d) := by
  by_cases hx : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)
  · exact (onCap_bound hf hd hu S d v₀ (parallel f (atDirection S d))).trans
      (mul_le_mul_left' (cost_split hf hx) _)
  have hz : onCap (δ/2) (lift (target f S v₀ δ)) d = 0 := by
    unfold onCap lift
    refine (lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_mem
      (HSL.cap_meas d (δ/2))).mono fun e he => ?_)).trans (lintegral_zero)
    exact (congrArg ENNReal.ofReal (target_vanish (f := f) hx hd he)).trans ENNReal.ofReal_zero
  rw [hz]
  exact zero_le _

end Fisher.LocalCap
end FengWangKac.Boltzmann
