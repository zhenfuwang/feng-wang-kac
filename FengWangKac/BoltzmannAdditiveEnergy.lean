import FengWangKac.BoltzmannAdditiveProduction
import FengWangKac.BoltzmannThermalTest

/-! # Uniform exponential moments of the additive energy weight under Gaussian envelopes -/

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
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

open Sums

def linearEnergy (v : Velocity) := 1+‖v‖^2

def linearMoment (C a : ℝ) := ∫ v, bell (C*exp (a/2)) (a/2) v

theorem linearMoment_nonneg (hC : 0 ≤ C) (a : ℝ) : 0 ≤ linearMoment C a :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg hC (exp_pos _).le) (exp_pos _).le

theorem TwoGaussians.linear_moment (h : TwoGaussians f c C a A) (hf : PositiveDensity f) :
    ExpWeight (hf.law : Measure Velocity) linearEnergy (a/2) (linearMoment C a) := by
  have hi : Integrable (bell (C*exp (a/2)) (a/2)) :=
    (gaussian_integrable_velocity (half_pos h.decay)).const_mul _
  have he (v : Velocity) : exp (a/2*linearEnergy v)*f v ≤ bell (C*exp (a/2)) (a/2) v := by
    refine (mul_le_mul_of_nonneg_left (h.upper v) (exp_pos _).le).trans_eq ?_
    rw [bell,bell,mul_left_comm,mul_assoc C,← exp_add,← exp_add,linearEnergy]
    congr 2
    ring
  have hm : Measurable (fun v => exp (a/2*linearEnergy v)) := by unfold linearEnergy; fun_prop
  have hj : Integrable (fun v => exp (a/2*linearEnergy v)*f v) :=
    hi.mono' (hm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable) (ae_of_all _ fun v =>
      (Real.norm_of_nonneg (mul_pos (exp_pos _) (hf.pos v)).le).trans_le (he v))
  refine ⟨half_pos h.decay,fun _ => add_nonneg zero_le_one (sq_nonneg _),by
    unfold linearEnergy; fun_prop,(velocityLaw_integrable hf).mpr hj,?_⟩
  rw [PositiveDensity.integral_law,linearMoment]
  exact integral_mono hj hi he

theorem centered_energy (hf : PositiveDensity f)
    (hg : Expected (hf.law : Measure Velocity) (fun v => ‖v‖^2) 3) (hC : 0 ≤ C)
    (he : ∀ p, |excess W f p| ≤ C * energy p) (v w : Velocity) :
    |centered W f (v,w)| ≤ 3*C*(linearEnergy v+linearEnergy w) := by
  refine (centered_additive hf hg hC (fun v w => he (v,w)) v w).trans ?_
  unfold linearEnergy
  linarith only [mul_nonneg hC (sq_nonneg ‖v‖),mul_nonneg hC (sq_nonneg ‖w‖)]

end FengWangKac.Boltzmann
