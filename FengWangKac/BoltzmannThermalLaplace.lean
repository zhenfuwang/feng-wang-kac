import FengWangKac.BoltzmannThermal
import FengWangKac.EmpiricalLaw
import FengWangKac.BoltzmannSector

/-! # Laplace transform and exponential energy moment of a three-dimensional Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}

theorem thermal_tilt (ha : 0 < a) (w v ξ : Velocity) :
    exp ⟪v,ξ⟫_ℝ * thermal a w v =
      exp (⟪w,ξ⟫_ℝ + a*‖ξ‖^2/2) * thermal a (w+a • ξ) v := by
  have he : ‖v-(w+a • ξ)‖^2 =
      ‖v-w‖^2 + (a*‖ξ‖)^2 - 2*(a*(⟪v,ξ⟫_ℝ-⟪w,ξ⟫_ℝ)) := by
    rw [← sub_sub,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg ha.le,
      real_inner_smul_right,inner_sub_left]
    ring
  unfold thermal bell
  rw [mul_left_comm,mul_left_comm (exp (_+_)),← exp_add,← exp_add,he]
  congr 2
  field_simp
  ring

theorem thermal_laplace (ha : 0 < a) (w ξ : Velocity) :
    (∫ v, exp ⟪v,ξ⟫_ℝ ∂((thermal_density ha w).law : Measure Velocity)) =
      exp (⟪w,ξ⟫_ℝ + a*‖ξ‖^2/2) := by
  rw [PositiveDensity.integral_law]
  simp_rw [fun v => thermal_tilt ha w v ξ]
  rw [integral_const_mul,(thermal_density ha _).mass,mul_one]

def gaussianFactor (a s : ℝ) := (1-2*a*s) ^ (-(3/2:ℝ))

theorem gaussianFactor_pos (hs : 2*a*s < 1) : 0 < gaussianFactor a s :=
  Real.rpow_pos_of_pos (sub_pos.mpr hs) _

theorem thermal_energy_tilt (ha : 0 < a) (hs : 2*a*s < 1) (v : Velocity) :
    exp (s*‖v‖^2) * thermal a 0 v =
      gaussianFactor a s * thermal (a/(1-2*a*s)) 0 v := by
  have hp := sub_pos.mpr hs
  have he : gaussianFactor a s * thermalScale (a/(1-2*a*s)) = thermalScale a := by
    unfold thermalScale gaussianFactor
    rw [← mul_div_assoc,Real.div_rpow (by positivity) hp.le,Real.rpow_neg hp.le]
    field_simp
  unfold thermal bell
  rw [sub_zero,mul_left_comm,← exp_add,← mul_assoc _ (thermalScale _),he]
  congr 2
  field_simp
  ring

theorem thermal_energy (ha : 0 < a) (hs : 2*a*s < 1) :
    (∫ v, exp (s*‖v‖^2) ∂((thermal_density ha 0).law : Measure Velocity)) =
      gaussianFactor a s := by
  rw [PositiveDensity.integral_law]
  simp_rw [thermal_energy_tilt ha hs]
  rw [integral_const_mul,(thermal_density (div_pos ha (sub_pos.mpr hs)) _).mass,mul_one]

end FengWangKac.Boltzmann
