import FengWangKac.BoltzmannAppendixScatteringMotion

/-! # Writing both contact tests as linear combinations of transported fields -/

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

def testWeight (D E : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  (1 - D*E) / f v

theorem first_at_node (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    firstForm f γ K v ξ θ z₀ =
      testWeight (2 * slope f v ξ / K) (slope f v ξ) f v * scattering f θ (node v z₀) +
      (2 * slope f v ξ / K / f v) * moving (scattering f θ) γ ξ (node v z₀) := by
  rw [firstForm_eq,moving_node _ _ _ _ hx,scattering_first hf hp _ _ _ hx,scattering_at hp,
    testWeight]
  unfold defect
  field_simp [(hp v).ne']
  ring

theorem second_at_node (hf : ContDiff ℝ 2 f) (hp : ∀ v, 0 < f v)
    (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) (hx : 0 < z₀.1) :
    secondForm f γ K v ξ η θ z₀ =
      testWeight K⁻¹ (bend f v ξ η) f v * scattering f θ (node v z₀) +
      (K⁻¹ / f v) * moving (moving (scattering f θ) γ ξ) γ η (node v z₀) := by
  have hd : ContDiff ℝ 2 (scattering f θ) :=
    (rayProduct_smooth hf _ _).sub (rayProduct_smooth hf _ _)
  rw [secondForm_eq,twice_moving hd _ _ _ _ hx,scattering_second hf hp _ _ _ _ hx,
    scattering_first hf hp _ _ _ hx,scattering_first hf hp _ _ _ hx,scattering_at hp,
    testWeight]
  unfold mixedError defect
  field_simp [(hp v).ne']
  ring

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
