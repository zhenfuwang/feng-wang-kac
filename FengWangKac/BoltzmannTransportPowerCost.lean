import FengWangKac.BoltzmannTransportPowerPair

/-! # Two-label cost of a bounded approximation to a velocity moment -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}

theorem energy_envelope {v : Velocity} (hv : ‖v‖^2 ≤ M) (j : ℕ) :
    (energyTest 0 j).ψ v ∈ Icc 0 M :=
  ⟨((energyTest 0 j).regular.range v).1,(by simpa using energyTest_le 0 v j :
    (energyTest 0 j).ψ v ≤ ‖v‖^2).trans hv⟩

theorem energy_increment {v w : Velocity} (hv : ‖v‖^2 ≤ M) (hw : ‖w‖^2 ≤ M) (j : ℕ) :
    |(energyTest 0 j).ψ v - (energyTest 0 j).ψ w| ≤ (2*√M)*‖v-w‖ :=
  (truncation_diff j v w).trans (mul_le_mul_of_nonneg_right
    ((add_le_add (le_sqrt_of_sq_le hv) (le_sqrt_of_sq_le hw)).trans_eq (two_mul _).symm)
    (norm_nonneg _))

theorem energy_coordinates (z : Event) :
    ‖(before z).1‖^2 ≤ energy (before z) ∧ ‖(before z).2‖^2 ≤ energy (before z) ∧
    ‖(after z).1‖^2 ≤ energy (before z) ∧ ‖(after z).2‖^2 ≤ energy (before z) := by
  refine ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _),?_⟩
  rw [show energy (before z) = energy (after z) from (energy_outgoing _ _).symm]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _),le_add_of_nonneg_left (sq_nonneg _)⟩

theorem complementary_shifts (z : Event) :
    ‖(after z).2-(before z).2‖ = ‖(before z).1-(after z).1‖ := by
  rw [after,before,outgoing_shift]
  congr 1
  dsimp
  abel

theorem truncation_change (n j : ℕ) (z : Event) :
    |pairChange (truncation n j).ψ z| ≤
      coefficient n * energy (before z)^n * (speed (before z)*‖(before z).1-(after z).1‖) := by
  obtain ⟨ha,hb,hc,hd⟩ := energy_coordinates z
  have h₁ := energy_increment hd hb j
  rw [complementary_shifts] at h₁
  have h₂ := energy_increment hd hc j
  have h₃ := energy_increment hb ha j
  rw [norm_sub_rev (after z).2,show ‖(after z).1-(after z).2‖ = speed (before z) from
    speed_outgoing _ _] at h₂
  rw [norm_sub_rev (before z).2,show ‖(before z).1-(before z).2‖ = speed (before z) from rfl]
    at h₃
  have he := energy_nonneg (before z)
  have hs := speed_nonneg (before z)
  have hp : 2*√(energy (before z))*‖(before z).1-(after z).1‖*
      (2*√(energy (before z))*speed (before z)) =
      4*energy (before z)*(speed (before z)*‖(before z).1-(after z).1‖) := by
    rw [mul_mul_mul_comm,← sq,mul_pow,sq_sqrt he]
    ring
  apply power_cancellation (energy_envelope ha j) (energy_envelope hb j)
    (energy_envelope hc j) (energy_envelope hd j) _ _ _ n
  · exact (energyTest_change j 0 z).trans_eq (mul_assoc _ _ _)
  · exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq hp
  · rw [mul_comm]
    exact (mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)).trans_eq hp

end Transport
end FengWangKac.Boltzmann
