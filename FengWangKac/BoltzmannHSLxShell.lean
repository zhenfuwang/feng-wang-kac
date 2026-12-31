import FengWangKac.BoltzmannHSLxAngularRoot

/-! # Weighted collision mismatch on a single energy shell -/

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


def mismatchCost (f : Velocity → ℝ) (W : Pair → ℝ) (x : Event) :=
  W (before x) * mismatch (product f f (before x)) (product f f (after x))

def squares (f : Velocity → ℝ) (p : Pair) :=
  ‖logGradient f p.1‖^2 + ‖logGradient f p.2‖^2

def weightedCost (f : Velocity → ℝ) (W : Pair → ℝ) (γ : ℝ) (p : Pair) :=
  speed p ^ γ * W p * speed p ^ 2 * product f f p * squares f p

theorem mismatchCost_nonneg (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p) (x : Event) :
    0 ≤ mismatchCost f W x := by
  have hp := hf.density.pos
  unfold mismatchCost mismatch product
  exact mul_nonneg (hw _) (div_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (hp _).le (hp _).le) (mul_nonneg (hp _).le (hp _).le)))

theorem mismatchCost_meas (hf : Datum f C a L) (hw : Measurable W) :
    Measurable (mismatchCost f W) := by
  have hp := hf.smooth.continuous.measurable
  have hh : Measurable (product f f) :=
    (hp.comp measurable_fst).mul (hp.comp measurable_snd)
  have ha : Measurable after := continuous_outgoing.measurable
  have hb : Measurable before := measurable_fst
  exact (hw.comp hb).mul ((((hh.comp hb).sub (hh.comp ha)).pow_const (2:ℕ)).div
    ((hh.comp hb).add (hh.comp ha)))

theorem weightedCost_nonneg (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p)
    (γ : ℝ) (p : Pair) : 0 ≤ weightedCost f W γ p := by
  have hs := speed_nonneg p
  have hh := hw p
  have h₁ := hf.density.pos p.1
  have h₂ := hf.density.pos p.2
  unfold weightedCost product squares
  positivity

theorem weightedCost_meas (hf : Datum f C a L) (hw : Measurable W) (γ : ℝ) :
    Measurable (weightedCost f W γ) := by
  have hp := hf.smooth.continuous.measurable
  have hs := measurable_score hf
  have ht := continuous_speed.measurable
  unfold weightedCost product squares
  fun_prop

theorem gradient_difference_le (f : Velocity → ℝ) (p : Pair) :
    ‖difference f p‖^2 ≤ 2 * squares f p := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  unfold squares
  nlinarith [sq_nonneg (‖logGradient f p.1‖ - ‖logGradient f p.2‖)]

theorem shell_field (hf : Datum f C a L) (S : Shell) (e : Direction) :
    field (shellLog f S) e ≤
      (S.2:ℝ)^2 * product f f (atDirection S e) * squares f (atDirection S e) / 4 := by
  have hn : 0 ≤ product f f (atDirection S e) :=
    mul_nonneg (hf.density.pos _).le (hf.density.pos _).le
  rw [field,shell_exp hf.density,shell_gradient hf,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    div_pow]
  linarith only [mul_le_mul_of_nonneg_left (gradient_difference_le f (atDirection S e))
    (show 0 ≤ (S.2:ℝ)^2 * product f f (atDirection S e) by positivity)]

theorem shell_contrast (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p)
    (hc : ∀ p σ, W (outgoing p σ) = W p) (S : Shell) (b : Angular) :
    circle b (sectionAt (mismatchCost f W) S) =
      ENNReal.ofReal (W (atDirection S pole)) * circle b (contrast (shellLog f S)) := by
  rw [circle,circle,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ⟨e,d⟩ => ?_
  have he := hc (atDirection S pole) e
  rw [outgoing_atDirection] at he
  simp only [sectionAt,mismatchCost,eventOf,before,after,outgoing_atDirection,he,
    contrast,shell_exp hf.density]
  rw [ENNReal.ofReal_mul (hw _),mul_left_comm]

theorem weighted_shell (hf : Datum f C a L) (hw : ∀ p, 0 ≤ W p)
    (hc : ∀ p σ, W (outgoing p σ) = W p) (S : Shell) (b : Angular) (γ : ℝ) :
    ENNReal.ofReal ((S.2:ℝ)^γ) * circle b (sectionAt (mismatchCost f W) S) ≤
      ENNReal.ofReal (b.betaTwo/4) *
        ∫⁻ e, ENNReal.ofReal (weightedCost f W γ (atDirection S e)) ∂surface := by
  rw [shell_contrast hf hw hc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (angular_contrast b (shell_smooth hf S) (shell_even f S))
      bot_le) bot_le).trans ?_
  simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun e => ?_
  have hr := Real.rpow_nonneg S.2.property.le γ
  have he := hc (atDirection S pole) e
  rw [outgoing_atDirection] at he
  rw [← ENNReal.ofReal_mul b.second_pos.le,← ENNReal.ofReal_mul (hw _),
    ← ENNReal.ofReal_mul hr,← ENNReal.ofReal_mul (div_nonneg b.second_pos.le (by norm_num : (0:ℝ) ≤ 4))]
  apply ENNReal.ofReal_le_ofReal
  rw [weightedCost,speed_atDirection,he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (shell_field hf S e) b.second_pos.le) (hw _)) hr).trans_eq ?_
  ring

end Fisher.Weighted
end FengWangKac.Boltzmann
