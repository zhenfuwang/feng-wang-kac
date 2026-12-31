import FengWangKac.BoltzmannHSLxChord

/-! # Linear error controlled by the first angular moment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


theorem angular_first (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (e : Direction) :
    (∫⁻ d, ENNReal.ofReal (powerWeight b 1 (dot e d)) ∂surface) =
      ENNReal.ofReal (angleMoment b 1) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hb.power_integrable hν e)
    (ae_of_all _ fun _ => powerWeight_nonneg _ _ _),angleMoment_eq]

theorem baseError_lintegral (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (γ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (baseError f x) ∂(full b γ).law) ≤
      ENNReal.ofReal (angleMoment b 1) * ∫⁻ p, ENNReal.ofReal (weightedCost f major γ p) := by
  have hh := (full b γ).measurable.ennreal_ofReal
  have hm := (baseError_meas hf).ennreal_ofReal
  rw [Rate.law,lintegral_withDensity_eq_lintegral_mul _ hh hm]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hh.mul hm).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [mul_comm,← angular_first hb hν (incoming p),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun d => ?_
  rw [← ENNReal.ofReal_mul ((full b γ).nonneg _),
    ← ENNReal.ofReal_mul (weightedCost_nonneg hf major_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (baseError_bound hf.density b γ p d)

theorem baseError_major (hf : Datum f C a L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    Integrable (baseError f) (full b γ).law ∧
      (∫ x, baseError f x ∂(full b γ).law) ≤
        angleMoment b 1 * ∫ p, weightedCost f major γ p := by
  have hn := baseError_nonneg hf.density
  have hs := baseError_lintegral hf hb hν γ
  rw [← ofReal_integral_eq_lintegral_ofReal (major_int hf hγ)
    (ae_of_all _ (weightedCost_nonneg hf major_nonneg γ)),
    ← ENNReal.ofReal_mul (angleMoment_nonneg _ _)] at hs
  have hj : Integrable (baseError f) (full b γ).law := by
    refine ⟨(baseError_meas hf).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hs.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn)] at hs
  refine ⟨hj,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rwa [ENNReal.toReal_ofReal (integral_nonneg hn),
    ENNReal.toReal_ofReal (mul_nonneg (angleMoment_nonneg _ _)
      (integral_nonneg (weightedCost_nonneg hf major_nonneg γ)))] at ht

theorem baseError_int (hf : Datum f C a L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    Integrable (baseError f) (full b γ).law := (baseError_major hf hγ hb hν).1

end Fisher.Weighted
end FengWangKac.Boltzmann
