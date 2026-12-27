import FengWangKac.BoltzmannSmearDerivatives
import FengWangKac.BoltzmannCubicRelaxation

/-! # Pointwise heat semigroup identities for Gaussian mixtures -/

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

theorem density_eq_of_law {g : Velocity → ℝ} (hf : PositiveDensity f)
    (hg : PositiveDensity g) (hc : Continuous f) (hc' : Continuous g)
    (he : (hf.law : Measure Velocity) = (hg.law : Measure Velocity)) : f = g := by
  have hh := (withDensity_eq_iff_of_sigmaFinite
    hf.integrable.aemeasurable.ennreal_ofReal hg.integrable.aemeasurable.ennreal_ofReal).mp he
  refine Measure.eq_of_ae_eq (μ := volume) ?_ hc hc'
  filter_upwards [hh] with v hv
  exact (ENNReal.ofReal_eq_ofReal_iff (hf.pos v).le (hg.pos v).le).mp hv

theorem thermalFactor_add (a c : ℝ) (ξ : Velocity) :
    thermalFactor (a+c) ξ = thermalFactor a ξ * thermalFactor c ξ := by
  unfold thermalFactor
  rw [← Complex.ofReal_mul,← exp_add]
  congr 2
  ring

theorem thermalLaw_add (ha : 0 < a) (hc : 0 < c) :
    thermalLaw (add_pos ha hc) = thermalLaw ha ∗ thermalLaw hc := by
  apply fourier_ext
  intro ξ
  rw [fourier_conv,fourier_thermal,fourier_thermal,fourier_thermal,thermalFactor_add]

theorem thermal_smear (ha : 0 < a) (hc : 0 < c) :
    thermal (a+c) 0 = smear c (thermalLaw ha) := by
  apply density_eq_of_law (thermal_density (add_pos ha hc) 0) (smear_density hc _)
    (continuous_thermal _ _) (smear_continuous hc)
  rw [smear_law hc]
  exact thermalLaw_add ha hc

theorem smear_add [IsProbabilityMeasure μ] (ha : 0 < a) (hc : 0 < c) :
    smear (a+c) μ = smear c (μ ∗ thermalLaw ha) := by
  apply density_eq_of_law (smear_density (add_pos ha hc) _) (smear_density hc _)
    (smear_continuous (add_pos ha hc)) (smear_continuous hc)
  rw [smear_law (add_pos ha hc),smear_law hc,thermalLaw_add ha hc,Measure.conv_assoc]

theorem thermal_derivatives (ha : 0 < a) (hτ : 0 ≤ τ) (hm : 0 < c) (hu : c ≤ τ)
    (hB : a+τ < B') :
    GaussianC2 (thermal (a+c) 0) (heatRatio a (B'-τ)*thermalScale (B'-τ)) (1/(2*B')) := by
  rw [add_comm,thermal_smear hm ha]
  apply LaplaceBound.smear_derivatives _ ha hτ hB
  intro ξ
  exact ((thermal_proxy hm) ξ).trans (exp_le_exp.mpr (by gcongr))

end FengWangKac.Boltzmann
