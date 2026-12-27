import FengWangKac.BoltzmannThermalSemigroup

/-! # Gaussian inversion for a smoothed measure, including singular initial laws -/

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

def inverseWave (ν : Measure Velocity) (A : Velocity → ℂ) (v : Velocity) :=
  ∫ ξ, wave ξ (-v) * A ξ ∂ν

theorem wave_add (ξ v w : Velocity) : wave ξ (v+w) = wave ξ v * wave ξ w := by
  rw [wave,inner_add_left,phase_add]
  rfl

theorem inverse_thermal (ha : 0 < a) (v w : Velocity) :
    (↑(thermal a w v) : ℂ) = (↑(thermalScale a) : ℂ) *
      ∫ ξ, wave ξ (-v) * wave ξ w ∂thermalLaw (inv_pos.mpr ha) := by
  have he (ξ : Velocity) : wave ξ (-v) * wave ξ w = wave (-v+w) ξ := by
    rw [← wave_add,wave,wave,real_inner_comm]
  simp_rw [he]
  rw [← fourier,fourier_thermal,thermalFactor,thermal,bell,Complex.ofReal_mul,
    neg_add_eq_sub,norm_sub_rev]
  congr 3
  ring

theorem wave_multiplier (h : Integrable φ₁ ν) (v : Velocity) :
    Integrable (fun ξ => wave ξ (-v)*φ₁ ξ) ν := by
  refine h.norm.mono' (by exact (by unfold wave phase; fun_prop :
    Continuous (fun ξ => wave ξ (-v))).aestronglyMeasurable.mul h.aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul,wave_norm,one_mul]

theorem fourier_integrable [IsProbabilityMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fourier μ) ν :=
  Integrable.of_bound fourier_continuous.aestronglyMeasurable _ (ae_of_all _ fourier_norm)

theorem smear_inversion [IsProbabilityMeasure μ] (ha : 0 < a) (v : Velocity) :
    (↑(smear a μ v) : ℂ) = (↑(thermalScale a) : ℂ) *
      inverseWave (thermalLaw (inv_pos.mpr ha)) (fourier μ) v := by
  let ν := thermalLaw (inv_pos.mpr ha)
  have hi : Integrable (Function.uncurry (fun w ξ => wave ξ (-v)*wave ξ w)) (μ.prod ν) := by
    refine Integrable.of_bound (by unfold Function.uncurry wave phase; fun_prop) 1
      (ae_of_all _ fun z => ?_)
    simp only [Function.uncurry,norm_mul,wave_norm,one_mul,le_refl]
  rw [smear,← integral_complex_ofReal]
  simp_rw [inverse_thermal ha]
  rw [integral_const_mul,integral_integral_swap hi]
  simp only [inverseWave,fourier,integral_const_mul,ν]

theorem smear_sub_inversion [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 < a) (v : Velocity) :
    (↑(smear a μ v - smear a ν v) : ℂ) = (↑(thermalScale a) : ℂ) *
      inverseWave (thermalLaw (inv_pos.mpr ha)) (fourier μ - fourier ν) v := by
  rw [Complex.ofReal_sub,smear_inversion ha,smear_inversion ha,← mul_sub,inverseWave,
    inverseWave,inverseWave,← integral_sub (wave_multiplier fourier_integrable _)
      (wave_multiplier fourier_integrable _)]
  simp only [Pi.sub_apply,mul_sub]

end FengWangKac.Boltzmann
