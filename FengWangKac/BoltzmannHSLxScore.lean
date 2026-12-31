import FengWangKac.BoltzmannHSLxPartners

/-! # A weighted one-body score for the singular convolution estimate -/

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


def scoreAmount (f : Velocity → ℝ) (v : Velocity) :=
  weight v * f v * ‖logGradient f v‖^2

theorem scoreAmount_nonneg (hf : PositiveDensity f) (v : Velocity) :
    0 ≤ scoreAmount f v := mul_nonneg
  (mul_nonneg (weight_pos _).le (hf.pos _).le) (sq_nonneg _)

theorem scoreAmount_int (hf : Datum f C a L) : Integrable (scoreAmount f) := by
  have hi := (Relaxation.weight_int hf.slice (by decide : 0 < 6)).const_mul (L^2)
  have hm : Measurable (scoreAmount f) :=
    (weight_continuous.measurable.mul hf.smooth.continuous.measurable).mul
      ((measurable_score hf).norm.pow_const (2:ℕ))
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [Real.norm_of_nonneg (scoreAmount_nonneg hf.density _),scoreAmount]
  refine (mul_le_mul_of_nonneg_left (score_square hf.control v)
    (mul_nonneg (weight_pos v).le (hf.density.pos _).le)).trans_eq ?_
  rw [Relaxation.weight,weight,show 6=2*3 by decide,pow_mul,bracket_sq,linearEnergy]
  ring

theorem scoreAmount_eq (hf : Datum f C a L) : (∫ v, scoreAmount f v) = info f := by
  rw [info,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [scoreAmount,score_norm,amplitude_energy hf.slice]
  ring

def portion (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  pairMultiplier γ p * product f f p * ‖logGradient f p.1‖^2

theorem portion_nonneg (hf : PositiveDensity f) (p : Pair) (γ : ℝ) :
    0 ≤ portion γ f p := by
  have hw := major_nonneg p
  have hv := hf.pos p.1
  have hu := hf.pos p.2
  have hr := speed_nonneg p
  unfold portion pairMultiplier product
  positivity

theorem portion_meas (hf : Datum f C a L) (γ : ℝ) : Measurable (portion γ f) := by
  have hs := continuous_speed.measurable
  have hh := measurable_score hf
  have hp := hf.smooth.continuous.measurable
  have hw := major_meas
  unfold portion pairMultiplier product
  fun_prop

theorem split_cost (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :
    weightedCost f major γ p = portion γ f p + portion γ f p.swap := by
  simp only [portion,pairMultiplier,weightedCost,major_swap,speed_swap,product,
    squares,Prod.fst_swap,Prod.snd_swap]
  ring

theorem portion_int (hf : Datum f C a L) (hγ : VerySoft γ) : Integrable (portion γ f) := by
  refine (major_int hf hγ).mono' (portion_meas hf _).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (portion_nonneg hf.density p _),split_cost]
  exact le_add_of_nonneg_right (portion_nonneg hf.density _ _)

theorem portion_exp (hf : Datum f C a L) (hγ : VerySoft γ) (v : Velocity) :
    Expected volume (fun w => portion γ f (v,w)) (18*scoreAmount f v * partnerMean γ f) := by
  have hn := scoreAmount_nonneg hf.density v
  refine ((partner_expected hf hγ v).scale (show 0 ≤ 18 * scoreAmount f v by positivity)).mono
    ((portion_meas hf _).comp measurable_prodMk_left)
    (fun w => portion_nonneg hf.density (v,w) _) ?_
  intro w
  have he := mul_le_mul_of_nonneg_right (partner_pointwise hf.density hγ v w)
    (mul_nonneg (hf.density.pos v).le (sq_nonneg ‖logGradient f v‖))
  simp only [portion,scoreAmount,product]
  linarith only [he]

theorem major_bound (hf : Datum f C a L) (hγ : VerySoft γ) :
    (∫ p, weightedCost f major γ p) ≤ 36 * partnerMean γ f * info f := by
  have hi := portion_int hf hγ
  have hj : Integrable (fun p : Pair => portion γ f p.swap) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  have hs : (∫ p : Pair, portion γ f p.swap) = ∫ p : Pair, portion γ f p :=
    integral_preserving Measure.measurePreserving_swap hi.aestronglyMeasurable
  have h₁ : (∫ p, portion γ f p) ≤ 18 * info f * partnerMean γ f := by
    rw [Measure.volume_eq_prod,integral_prod _ hi]
    have he := integral_mono hi.integral_prod_left
      (((scoreAmount_int hf).const_mul 18).mul_const (partnerMean γ f))
      (fun v => (portion_exp hf hγ v).le)
    rwa [integral_mul_const,integral_const_mul,scoreAmount_eq hf] at he
  simp_rw [split_cost]
  rw [integral_add hi hj,hs]
  linarith

end Fisher.Weighted
end FengWangKac.Boltzmann
