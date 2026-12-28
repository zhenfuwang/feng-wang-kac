import FengWangKac.BoltzmannAppendixSlopeAperture

/-! # The cutoff-independent logarithmic gradient contact principle -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem gradient_pair (hw : Weight f c C s A) (ha : SlopeTouch f C s K v ξ)
    (hγ : VerySoft γ) (hz : ζ ∈ Ioc (0:ℝ) 1)
    (hsmall : aperture ζ v * grade c C s A v ^ 2 ≤ 1/1024 ∧
      M * aperture ζ v * grade c C s A v ^ 2 ≤ 1/1024) :
    pairedControl γ M ζ (gradientPrice c C s A) v (shiftedTest f γ K v ξ) := by
  intro τ ht x hx
  have hr := ((aperture_le hz.1.le v).trans hz.2).trans
    (by simpa using Real.sin_le (half_pos Real.pi_pos).le : (1:ℝ) ≤ π/2)
  exact (shift_absorption hw ha hγ ht hx hr hsmall.1 hsmall.2).increase (shift_budget hw v x)

/-- The constants do not use the rough derivative bounds of the regularized solution. -/
theorem slope_principle (hb : PowerAngles b β ν₀ (π/2) l D') (hγ : VerySoft γ)
    (c C s A : ℝ) : SlopePrinciple b γ hb.exponent.1 c C s A := by
  obtain ⟨ζ,hz,hm⟩ := gradient_aperture (multiplier_positive hb).le c C s A
  let M := gradientPrice c C s A * grazingPrice b γ ν₀ l D' +
    farSlopeCost c C s A ζ * allowanceCost b γ
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro ε he f hg C' L hf K v ξ ha
  have hw : Weight f c C s A := ⟨hg,hf.smooth⟩
  exact (slope_reduction hb hγ he hz hf hw ha (gradientPrice_nonneg hw)
    (gradient_pair hw ha hγ hz (hm v))).trans
      (mul_le_mul_of_nonneg_right (le_max_right 0 M) (sq_nonneg _))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
