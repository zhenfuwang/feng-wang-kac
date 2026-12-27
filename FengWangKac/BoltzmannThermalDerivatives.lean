import FengWangKac.BoltzmannSmearBounds
import FengWangKac.ShortHeatKernelBounds
import FengWangKac.BoltzmannTaylor

/-! # First and second derivatives of a centered Gaussian via the heat kernel -/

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
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
open InnerProductSpace
variable {a' : ℝ}

open ShortHeat

theorem thermal_kernel (ha : 0 < a) : thermal a 0 = ShortHeat.kernel (a/2) := by
  funext v
  unfold thermal bell thermalScale ShortHeat.kernel
  rw [sub_zero,show 4*π*(a/2) = 2*π*a by ring,Real.rpow_neg (by positivity)]
  congr 2
  ring

theorem thermal_smooth (a : ℝ) : ContDiff ℝ 2 (thermal a 0) := by
  exact contDiff_const.mul (contDiff_const.mul
    (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))).exp

theorem kernel_second_major (hs : 0 < s) (z : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (ShortHeat.kernel s)) z‖ ≤ major s z := by
  let L := (toDual ℝ Velocity).toContinuousLinearEquiv.toContinuousLinearMap
  have he : fderiv ℝ (ShortHeat.kernel s) = L ∘ jet s := funext fun x => (kernel_space s x).fderiv
  rw [he,(L.hasFDerivAt.comp z (jet_diff s z).hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (jet_derivative_major hs z))
    (fun v => ?_)
  change ‖toDual ℝ Velocity (fderiv ℝ (jet s) z v)‖ ≤ _
  rw [(toDual ℝ Velocity).norm_map]
  exact ((fderiv ℝ (jet s) z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (jet_derivative_major hs z) (norm_nonneg _))

theorem thermal_test (ha : 0 < a) :
    TestBound (thermal a 0) (factor (a/2)*gain (2*(a/2))) := by
  have hs := half_pos ha
  refine ⟨mul_nonneg (factor_pos hs).le (gain_pos (by positivity)).le,thermal_smooth _,?_,?_,?_⟩
  · rw [thermal_kernel ha]
    exact fun z => (kernel_major hs z).trans (major_bound hs le_rfl z)
  · rw [thermal_kernel ha]
    exact fun z => (kernel_derivative_major hs z).trans (major_bound hs le_rfl z)
  rw [thermal_kernel ha]
  exact fun z => (kernel_second_major hs z).trans (major_bound hs le_rfl z)

end FengWangKac.Boltzmann
