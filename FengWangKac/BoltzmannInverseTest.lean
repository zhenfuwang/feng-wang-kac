import FengWangKac.BoltzmannInverseShift
import FengWangKac.BoltzmannDifferenceTest

/-! # A second-order inversion estimate with a Gaussian frequency law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

theorem inverseWave_test (hi : Integrable φ₁ ν) (h : Expected ν (frequencyWeight φ₁) C)
    (hD : 0 ≤ D) (hc : ContDiff ℝ 2 f)
    (he : ∀ v, (↑(f v) : ℂ) = (↑D : ℂ) * inverseWave ν φ₁ v) :
    TestBound f (D*C) := by
  have hC := (norm_nonneg _).trans (inverseWave_zero h 0)
  refine TestBound.of_differences hc (mul_nonneg hD hC) ?_ ?_ ?_
  · intro v
    rw [← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left (inverseWave_zero h _) hD
  · intro v w
    rw [← Complex.norm_real,Complex.ofReal_sub,he,he,← mul_sub,inverseWave_sub hi,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hD,mul_assoc]
    exact mul_le_mul_of_nonneg_left (inverseWave_first h _ _) hD
  intro v w z
  rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_sub,he,he,he,he,
    ← mul_sub,← mul_sub,← mul_sub,inverseWave_shift hi,inverseWave_shift hi,
    inverseWave_sub (waveShift_integrable hi z),norm_mul,Complex.norm_real,Real.norm_of_nonneg hD]
  refine (mul_le_mul_of_nonneg_left (inverseWave_second h _ _ _) hD).trans_eq ?_
  ring

theorem smear_smooth [IsProbabilityMeasure μ] (ha : 0 < a) :
    ContDiff ℝ 2 (smear a μ) := by
  rw [smear_translate]
  exact (thermal_test ha).translate_smooth

theorem smear_sub_test [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ha : 0 < a)
    (h : Expected (thermalLaw (inv_pos.mpr ha)) (frequencyWeight (fourier μ - fourier ν)) C) :
    TestBound (smear a μ - smear a ν) (thermalScale a*C) :=
  inverseWave_test (fourier_integrable.sub fourier_integrable) h (thermalScale_pos ha).le
    ((smear_smooth ha).sub (smear_smooth ha)) (smear_sub_inversion ha)

end FengWangKac.Boltzmann
