import FengWangKac.BoltzmannSquarePair

/-! # Density hypotheses for the probability and shell estimates with independent Gaussian exponents -/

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

structure ShellDensity (f : Velocity → ℝ) (a m L : ℝ) : Prop where
  density : PositiveDensity f
  continuous : Continuous f
  temperature : 0 < a
  bound_pos : 0 < L
  gaussian : ∃ A, TwoGaussians f (thermalScale a*m) (thermalScale a*L) (1/(2*a)) A

theorem ShellDensity.bounds (h : ShellDensity f a m L) :
    TwoGaussians f (thermalScale a*m) (thermalScale a*L) (1/(2*a)) h.gaussian.choose :=
  h.gaussian.choose_spec

theorem RegularSlice.shellDensity (h : RegularSlice f a m L) : ShellDensity f a m L :=
  ⟨h.density,h.continuous,h.temperature,h.bound_pos,_,h.bounds⟩

namespace ShellDensity

theorem radial_near (h : ShellDensity f a m L) (hR : 0 < R) (v : Velocity) :
    Expected (velocityLaw f) ((Metric.closedBall v R).indicator
      (fun w => radialFactor (-3) ‖v-w‖)) (inverseMass a L * R^2) := by
  have hs : Integrable (singular R) := integrable_inverse_square_ball R
  have hi : Integrable (fun w => singular R (v-w)) := (integrable_comp_sub_left _ v).mpr hs
  have hm : Measurable ((Metric.closedBall v R).indicator
      (fun w => radialFactor (-3) ‖v-w‖)) :=
    Measurable.indicator (by unfold radialFactor; fun_prop) Metric.isClosed_closedBall.measurableSet
  refine expected_density h.density hm
    (fun _ => indicator_nonneg (fun _ _ => radialFactor_nonneg _ (norm_nonneg _)) _)
    ⟨hi.const_mul (thermalScale a * L * R),?_⟩ ?_
  · rw [integral_const_mul,integral_sub_left_eq_self (singular R),singular_mass hR,inverseMass]
    exact le_of_eq (by ring)
  intro w
  rw [mul_comm,mul_assoc (thermalScale a * L)]
  refine mul_le_mul (h.bounds.upper_const w) ?_
    (indicator_nonneg (fun _ _ => radialFactor_nonneg _ (norm_nonneg _)) _)
    ((h.density.pos w).le.trans (h.bounds.upper_const w))
  by_cases hw : w ∈ Metric.closedBall v R
  · have hd : ‖v-w‖ ≤ R := by rwa [← dist_eq_norm,dist_comm,← Metric.mem_closedBall]
    have hv : v-w ∈ Metric.closedBall (0:Velocity) R := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hd
    rw [indicator_of_mem hw,singular,indicator_of_mem hv]
    simpa only [show (-3:ℝ) + 4 = 1 by norm_num,Real.rpow_one] using
      radialFactor_small (γ := -3) le_rfl (norm_nonneg _) hd
  rw [indicator_of_notMem hw]
  exact mul_nonneg hR.le (singular_nonneg _ _)

end ShellDensity

end FengWangKac.Boltzmann
