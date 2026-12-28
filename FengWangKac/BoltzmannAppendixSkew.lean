import FengWangKac.BoltzmannAppendixColumns

/-! # Horizontal variation of the transverse unit vector and its norm -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

/-- The derivative of the radius times the transported transverse vector. -/
def twist (F : Frame) (ξ : Velocity) :=
  ⟪ξ,ray F⟫_ℝ • side F - ⟪ξ,side F⟫_ℝ • ray F

theorem twist_perp (F : Frame) (ξ : Velocity) : ⟪ξ,twist F ξ⟫_ℝ = 0 := by
  rw [twist,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem twist_sq (F : Frame) (ξ : Velocity) :
    ‖twist F ξ‖ ^ 2 = ⟪ξ,ray F⟫_ℝ^2 + ⟪ξ,side F⟫_ℝ^2 := by
  rw [twist,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,side_ray,mul_zero,norm_smul,
    ray_norm,side_norm,mul_one,Real.norm_eq_abs,sq_abs,sub_zero]

theorem twist_le (F : Frame) (ξ : Velocity) : ‖twist F ξ‖ ≤ ‖ξ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [twist_sq,← columns_sq F ξ]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The radial and frame velocities of the two spokes. -/
theorem lift_columns (F : Frame) (ξ : Velocity) :
    (⟪ξ,ray F⟫_ℝ • ray F,⟪ξ,ray F⟫_ℝ • side F) +
      ⟪ξ,side F⟫_ℝ • (side F,-ray F) + ⟪ξ,normal F⟫_ℝ • (normal F,(0:Velocity)) =
        (ξ,twist F ξ) := by
  exact Prod.ext (resolve _ _) (by simp [twist,sub_eq_add_neg])

def outgoingJet (θ : ℝ) (F : Frame) (ξ : Velocity) :=
  cos θ • ξ + sin θ • twist F ξ

theorem outgoingJet_le (θ : ℝ) (F : Frame) (ξ : Velocity) :
    ‖outgoingJet θ F ξ‖ ≤ ‖ξ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [outgoingJet,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,twist_perp]
  simp only [mul_zero,add_zero,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (twist_le F ξ) 2
  have h₂ := congrArg (· * ‖ξ‖^2) (sin_sq_add_cos_sq θ)
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (sin θ)),h₂]

def leftJet (θ : ℝ) (F : Frame) (ξ : Velocity) := (2:ℝ)⁻¹ • (ξ + outgoingJet θ F ξ)
def rightJet (θ : ℝ) (F : Frame) (ξ : Velocity) := (2:ℝ)⁻¹ • (ξ - outgoingJet θ F ξ)

theorem split_jet (θ : ℝ) (F : Frame) (ξ : Velocity) :
    leftJet θ F ξ + rightJet θ F ξ = ξ := by
  unfold leftJet rightJet
  module

theorem right_split (θ : ℝ) (F : Frame) (ξ : Velocity) :
    rightJet θ F ξ = ((1-cos θ)/2) • ξ - (sin θ/2) • twist F ξ := by
  unfold rightJet outgoingJet
  module

theorem left_split (θ : ℝ) (F : Frame) (ξ : Velocity) :
    leftJet θ F ξ = ξ - rightJet θ F ξ :=
  eq_sub_of_add_eq (split_jet θ F ξ)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
