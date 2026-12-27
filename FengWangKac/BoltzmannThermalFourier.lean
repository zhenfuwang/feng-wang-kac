import FengWangKac.BoltzmannBobylev
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Fourier transform of the normalized thermal law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

abbrev thermalLaw (ha : 0 < a) : Measure Velocity := (thermal_density ha 0).law

def thermalFactor (a : ℝ) (ξ : Velocity) : ℂ := exp (-a*‖ξ‖^2/2)

theorem integral_density (hf : PositiveDensity f) (φ : Velocity → E) :
    (∫ v, φ v ∂(hf.law : Measure Velocity)) = ∫ v, f v • φ v := by
  rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,
    integral_withDensity_eq_integral_toReal_smul₀ hf.integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.pos _).le]

theorem thermal_integrand (a : ℝ) (ξ v : Velocity) :
    thermal a 0 v • wave ξ v =
      (thermalScale a : ℂ) * Complex.exp
        (-((1/(2*a) : ℝ) : ℂ)*‖v‖^2 + (-Complex.I)*⟪ξ,v⟫_ℝ) := by
  unfold thermal bell wave phase
  rw [sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_exp,mul_assoc,← Complex.exp_add,
    real_inner_comm ξ v]
  congr 2
  push_cast
  ring

theorem fourier_thermal_raw (ha : 0 < a) (ξ : Velocity) :
    let d := ((1/(2*a) : ℝ) : ℂ)
    fourier (thermalLaw ha) ξ =
      ((thermalScale a : ℂ) * (π / d) ^ (Module.finrank ℝ Velocity / 2 : ℂ)) *
        thermalFactor a ξ := by
  intro d
  have hd : 0 < d.re := by
    rw [show d = ((1/(2*a) : ℝ) : ℂ) from rfl,Complex.ofReal_re]
    positivity
  rw [fourier,thermalLaw,integral_density]
  simp_rw [thermal_integrand]
  rw [integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sq_norm_add hd (-Complex.I) ξ,
    ← mul_assoc,thermalFactor,Complex.ofReal_exp]
  congr 2
  rw [neg_sq,Complex.I_sq]
  unfold d
  push_cast
  have ha' : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem fourier_thermal (ha : 0 < a) (ξ : Velocity) :
    fourier (thermalLaw ha) ξ = thermalFactor a ξ := by
  have h := fourier_thermal_raw ha 0
  rw [fourier_zero] at h
  simp only [thermalFactor,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_div,exp_zero,Complex.ofReal_one,mul_one] at h
  rw [fourier_thermal_raw,h.symm,one_mul]

theorem split_thermal (a : ℝ) (ξ : Velocity) (σ : Direction) :
    thermalFactor a (splitFreq ξ σ).1 * thermalFactor a (splitFreq ξ σ).2 =
      thermalFactor a ξ := by
  rw [thermalFactor,thermalFactor,thermalFactor,← Complex.ofReal_mul,← exp_add,
    ← add_div,← mul_add,split_energy]

end FengWangKac.Boltzmann
