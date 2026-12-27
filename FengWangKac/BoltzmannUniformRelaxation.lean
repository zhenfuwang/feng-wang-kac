import FengWangKac.BoltzmannFrequencyMoments

/-! # Exponential relaxation in the uniform norm through two derivatives -/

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

def uniformAmplitude (a τ : ℝ) := thermalScale (a/2) * frequencyConstant (a/2) τ

theorem uniformAmplitude_nonneg (ha : 0 < a) (hτ : 0 ≤ τ) :
    0 ≤ uniformAmplitude a τ :=
  mul_nonneg (thermalScale_pos (half_pos ha)).le (frequencyConstant_nonneg (half_pos ha) hτ)

/-- Use half the initial temperature for the Fourier comparison and half for
inversion. This keeps the full temporal exponent in the uniform estimate. -/
theorem wildDensity_uniform_relaxation [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ t) :
    TestBound (wildDensity b a μ t - thermal (a+temperature μ) 0)
      (uniformAmplitude a τ * fourierDecay b t) := by
  haveI := wild_prob (μ := μ) hb ht
  have hh := half_pos ha
  have hm := add_pos_of_pos_of_nonneg hh (temperature_nonneg μ)
  have he := smear_sub_test hh (h.frequency_moments hb hh ht)
  rw [← smear_add hh hh,add_halves,← thermal_smear hm hh,
    show a/2 + temperature μ + a/2 = a+temperature μ by ring,
    mul_comm (fourierDecay b t),← mul_assoc] at he
  rw [wildDensity,smearCurve_eq _ _ ht]
  exact he

end FengWangKac.Boltzmann
