import FengWangKac.BoltzmannLongSpreading
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-! # The three-dimensional Sobolev estimate in integral form -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

open scoped NNReal

theorem integral_power {E : Type*} [NormedAddCommGroup E] {F : Velocity → E}
    (h : Continuous F) {p : ℕ} (hp : 0 < p) :
    (∫ v, ‖F v‖^p) = (eLpNorm F (p : ℝ≥0∞) volume).toReal ^ p := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (μ := volume) (f := F)
    (show (p : ℝ≥0) ≠ 0 by exact_mod_cast hp.ne')
  simp only [NNReal.coe_natCast,ENNReal.coe_natCast,ENNReal.rpow_natCast] at he
  rw [← ENNReal.toReal_pow,he,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun v => pow_nonneg (norm_nonneg _) p) (h.norm.pow p).aestronglyMeasurable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

def sobolevFactor : ℝ :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Velocity) 2

theorem compact_sobolev (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ v, ‖f v‖^6) ≤ sobolevFactor^6 * (∫ v, ‖fderiv ℝ f v‖^2)^3 := by
  have hd := hf.continuous_fderiv le_rfl
  have he := eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume hf hc
    (p := 2) (p' := 6) (by norm_num)
    (by simp [Velocity])
    (by norm_num [Velocity,finrank_euclideanSpace_fin])
  have hh := hd.memLp_of_hasCompactSupport (μ := volume) (p := ((2:ℝ≥0):ℝ≥0∞)) (hc.fderiv ℝ)
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hh.2.ne) he
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at ht
  norm_num at ht
  rw [integral_power hf.continuous (by decide : 0 < 6),
    integral_power hd (by decide : 0 < 2)]
  norm_num
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg ht 6).trans_eq ?_
  unfold sobolevFactor
  ring

end LongTime

end FengWangKac.Boltzmann
