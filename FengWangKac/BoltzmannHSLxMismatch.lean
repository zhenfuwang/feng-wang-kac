import FengWangKac.BoltzmannHSLxShell

/-! # A shell-invariant weighted mismatch estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem weighted_lintegral (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p)
    (hm : Measurable W) (hc : ∀ p σ, W (outgoing p σ) = W p)
    (b : Angular) (γ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (mismatchCost f W x) ∂(full b γ).law) ≤
      ENNReal.ofReal (b.betaTwo/4) * ∫⁻ p, ENNReal.ofReal (weightedCost f W γ p) := by
  have hi := (weightedCost_meas hf hm γ).ennreal_ofReal
  have hh : Measurable (fun z => ENNReal.ofReal (weightedCost f W γ
      (Function.uncurry atDirection z))) := hi.comp shell_preserving.measurable
  rw [shell_integral b γ (mismatchCost_meas hf hm),
    ← shell_preserving.lintegral_comp hi,lintegral_prod _ hh.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun S => weighted_shell hf hw hc S b γ

/-- Arbitrary nonnegative collision invariants may be inserted, including singular
radial factors whenever the single-pair estimate is integrable. -/
theorem weighted_mismatch (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p)
    (hm : Measurable W) (hc : ∀ p σ, W (outgoing p σ) = W p)
    (hi : Integrable (weightedCost f W γ)) (b : Angular) :
    Integrable (mismatchCost f W) (full b γ).law ∧
      (∫ x, mismatchCost f W x ∂(full b γ).law) ≤
        b.betaTwo/4 * ∫ p, weightedCost f W γ p := by
  have hn := mismatchCost_nonneg hf hw
  have hs := weighted_lintegral hf hw hm hc b γ
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (weightedCost_nonneg hf hw γ)),← ENNReal.ofReal_mul
      (div_nonneg b.second_pos.le (by norm_num))] at hs
  have hj : Integrable (mismatchCost f W) (full b γ).law := by
    refine ⟨(mismatchCost_meas hf hm).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hs.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn)] at hs
  refine ⟨hj,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rwa [ENNReal.toReal_ofReal (integral_nonneg hn),ENNReal.toReal_ofReal (mul_nonneg (div_nonneg b.second_pos.le (by norm_num))
    (integral_nonneg (weightedCost_nonneg hf hw γ)))] at ht

end Fisher.Weighted
end FengWangKac.Boltzmann
