import FengWangKac.BoltzmannHSLxErrors
import FengWangKac.BoltzmannAngularPowers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Angular integrability of the linear mismatch error -/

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


theorem chord_le_angle (e d : Direction) :
    ‖(e:Velocity) - d‖ ≤ arccos (dot e d) := by
  have h : 1 - (arccos (dot e d))^2 / 2 ≤ cos (arccos (dot e d)) :=
    Real.one_sub_sq_div_two_le_cos
  rw [Real.cos_arccos (abs_le.mp (abs_dot e d)).1 (abs_le.mp (abs_dot e d)).2] at h
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.arccos_nonneg _),norm_sub_sq_real,unit_norm,unit_norm]
  unfold dot at *
  linarith

theorem baseError_nonneg (hf : PositiveDensity f) (x : Event) : 0 ≤ baseError f x := by
  have h₁ := hf.pos (before x).1
  have h₂ := hf.pos (before x).2
  have hs := speed_nonneg (before x)
  unfold baseError product
  positivity

theorem baseError_meas (hf : Datum f C a L) : Measurable (baseError f) := by
  have hs := continuous_speed.measurable
  have hh := measurable_score hf
  have hp := hf.smooth.continuous.measurable
  have hw : Measurable pairSize := measurable_const.add continuous_energy.measurable
  have hi : Measurable (fun p : Pair => (incoming p : Velocity)) :=
    measurable_subtype_coe.comp measurable_incoming
  have hm : Measurable (product f f) :=
    (hp.comp measurable_fst).mul (hp.comp measurable_snd)
  have hn : Measurable (squares f) :=
    ((hh.comp measurable_fst).norm.pow_const (2:ℕ)).add
      ((hh.comp measurable_snd).norm.pow_const (2:ℕ))
  have hx := (((hw.pow_const (2:ℕ)).mul hs).mul hm).mul hn
  exact (hx.comp measurable_fst).mul ((hi.comp measurable_fst).sub
    (measurable_subtype_coe.comp measurable_snd)).norm

theorem baseError_bound (hf : PositiveDensity f) (b : Angular) (γ : ℝ)
    (p : Pair) (d : Direction) :
    full b γ (p,d) * baseError f (p,d) ≤
      weightedCost f major γ p * powerWeight b 1 (dot (incoming p) d) := by
  let Z := product f f p * squares f p
  have hf₁ := hf.pos p.1
  have hf₂ := hf.pos p.2
  have hz : 0 ≤ Z := by unfold Z product squares; positivity
  have hp := pairSize_pos p
  have hs := speed_nonneg p
  have he : speed p ^ γ * (pairSize p^2 * speed p) ≤ speed p ^ γ * major p * speed p^2 := by
    rw [mul_assoc,major_speed]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
      (Real.rpow_nonneg hs _)
  have hh := b.nonneg (dot (incoming p) d)
  refine (mul_le_mul_of_nonneg_right (full_dom b γ p d)
    (baseError_nonneg hf _)).trans ?_
  trans (speed p ^ γ * (pairSize p^2 * speed p) * Z) *
      (b (dot (incoming p) d) * ‖(incoming p:Velocity)-d‖)
  · simp only [baseError,before,Z,squares]
    exact le_of_eq (by ring)
  rw [powerWeight,Real.rpow_one,weightedCost,mul_assoc _ (product f f p)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he hz)
    (mul_le_mul_of_nonneg_left (chord_le_angle _ _) hh) (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (major_nonneg _)) (sq_nonneg _)) hz)

end Fisher.Weighted
end FengWangKac.Boltzmann
