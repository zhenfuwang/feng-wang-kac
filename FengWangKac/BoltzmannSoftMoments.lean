import FengWangKac.BoltzmannRegularSlice
import FengWangKac.BoltzmannThermalMoments
import FengWangKac.MomentGrowthKernel

/-! # Velocity moments and translated inverse-square bounds for a regular slice -/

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
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}

open Sums MomentGrowth

theorem expected_density (hf : PositiveDensity f) (hm : Measurable ψ)
    (hp : ∀ v, 0 ≤ ψ v) (hh : Expected volume H C)
    (he : ∀ v, ψ v * f v ≤ H v) : Expected (velocityLaw f) ψ C := by
  have hi : Integrable (fun v => ψ v * f v) :=
    hh.integrable.mono' (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
      (ae_of_all _ fun v => (Real.norm_of_nonneg
        (mul_nonneg (hp v) (hf.pos v).le)).trans_le (he v))
  refine ⟨(velocityLaw_integrable hf).mpr hi,?_⟩
  rw [velocityLaw_integral hf]
  exact (integral_mono hi hh.integrable he).trans hh.le

def inverseMass (a L : ℝ) := thermalScale a * L * ∫ z, fluxSingularity z

theorem inverseMass_nonneg (ha : 0 < a) (hL : 0 ≤ L) : 0 ≤ inverseMass a L :=
  mul_nonneg (mul_nonneg (thermalScale_pos ha).le hL)
    (integral_nonneg (singular_nonneg 1))

namespace RegularSlice

theorem energy_bound (h : RegularSlice f a m L) :
    Expected (velocityLaw f) (fun v => ‖v‖^2) (L*(3*a)) := by
  have hp := thermal_density h.temperature 0
  have he : Expected volume (fun v => ‖v‖^2 * thermal a 0 v) (3*a) := by
    refine ⟨(velocityLaw_integrable hp).mp (thermal_proxy h.temperature).integrable_energy,?_⟩
    rw [← hp.integral_law]
    exact (thermal_moments h.temperature).1.le
  refine expected_density h.density (by fun_prop) (fun _ => sq_nonneg _)
    (he.scale h.bound_pos.le) ?_
  intro v
  rw [h.factor v]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.upper v)
    (hp.pos v).le) (sq_nonneg ‖v‖)).trans_eq ?_
  ring

theorem singular_bound (h : RegularSlice f a m L) (hR : 0 < R) (v : Velocity) :
    Expected (velocityLaw f) (fun w => singular R (v-w)) (inverseMass a L * R) := by
  have hs : Integrable (singular R) := integrable_inverse_square_ball R
  have hi : Integrable (fun w => singular R (v-w)) := (integrable_comp_sub_left _ v).mpr hs
  have hm : Measurable (fun w => singular R (v-w)) :=
    (Measurable.indicator (by fun_prop : Measurable (fun z : Velocity => (‖z‖ ^ 2)⁻¹))
      Metric.isClosed_closedBall.measurableSet).comp (measurable_const.sub measurable_id)
  refine expected_density h.density hm (fun _ => singular_nonneg _ _)
    ⟨hi.const_mul (thermalScale a * L),?_⟩ ?_
  · rw [integral_const_mul,integral_sub_left_eq_self (singular R),singular_mass hR,inverseMass]
    exact le_of_eq (by ring)
  intro w
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (h.bounds.upper_const w) (singular_nonneg _ _)

end RegularSlice

end FengWangKac.Boltzmann
