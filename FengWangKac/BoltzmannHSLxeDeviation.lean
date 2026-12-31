import FengWangKac.BoltzmannHSLxePopulation
import FengWangKac.BoltzmannPredictProfile

/-! # Sample momentum and energy as observables of an unrevealed block -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Late

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open JointEntropyPair Sharp Sums InformationTheory LongTime KacFisherPropagation
open ParticleFI ParticleFI.Marginal Continuation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {m : ℕ} {j₁ : Fin n} {i₁ i₂ : Fin m}
variable {ξ₀ : Velocity} {h₁ h₂ g₁ g₂ : Velocity → ℝ}
variable {M₀ M₁ M₂ K₁ K₂ δ₀ c₀ a₀ B : ℝ}
variable {L₁ L₂ : Configuration n → ℝ}
variable {V₁ V₂ : Configuration m}
variable {V₃ : Fin n → Configuration n → ℝ}
variable {μ : Measure (Configuration n)}
variable {q₁ q₂ : Pair → ℝ}

def sampleBulk (Y : Configuration m) : Velocity := (m:ℝ)⁻¹ • ∑ i, Y i

def sampleKinetic (Y : Configuration m) : ℝ := (∑ i, ‖Y i‖^2) / m

def deviation (f : Velocity → ℝ) (Y : Configuration m) :=
  ‖sampleBulk Y - bulk f‖ + |sampleKinetic Y - LongTime.kinetic f|

theorem deviation_nonneg (f : Velocity → ℝ) (Y : Configuration m) : 0 ≤ deviation f Y :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

theorem deviation_meas (f : Velocity → ℝ) (m : ℕ) :
    Measurable (deviation f (m := m)) := by
  unfold deviation sampleBulk sampleKinetic
  fun_prop

theorem sample_project (Y : Configuration m) (z : Velocity) :
    ⟪sampleBulk Y,z⟫_ℝ = (∑ i, ⟪Y i,z⟫_ℝ) / m := by
  rw [sampleBulk,real_inner_smul_left,sum_inner,div_eq_inv_mul]

end Late
end FengWangKac.Boltzmann
