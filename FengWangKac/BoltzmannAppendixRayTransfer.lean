import FengWangKac.BoltzmannAppendixRayIntegral

/-! # Transfer formulas using only decay and vanishing on the diagonal -/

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

def rayAverage (γ : ℝ) (Φ : RayField) (v : Velocity) :=
  ∫ x, sample Φ v x ∂spinLaw γ

theorem RayDecay.first_transfer (h : RayDecay Φ M) (hz : Vanishes Φ)
    (hγ : VerySoft γ) (v : Velocity) (hξ : ‖ξ‖ = 1) :
    rayAverage γ (fixed Φ ξ) v = rayAverage γ (moving Φ γ ξ) v :=
  move_once h.regular hγ hξ (h.damped hz v) (h.fixed_int hγ v hξ) (h.moving_int hz hγ v hξ)

theorem RayDecay.second_transfer (h : RayDecay Φ M) (hz : Vanishes Φ) (hf : Flat Φ)
    (hγ : VerySoft γ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    rayAverage γ (fixed (fixed Φ η) ξ) v = rayAverage γ (moving (moving Φ γ ξ) γ η) v :=
  move_twice h.smooth hγ hξ hη (h.damped_fixed hf v hη) (h.damped_moving hz hf hγ v hξ)
    (h.twice_fixed_int hγ v hξ hη) (h.mixed_int hf hγ v hξ hη) (h.twice_moving_int hz hf hγ v hξ hη)

theorem rayAggregate (γ : ℝ) (v : Velocity) {P Q : RayField} {g : Spin → ℝ}
    (hP : Integrable (sample P v) (spinLaw γ)) (hQ : Integrable (sample Q v) (spinLaw γ))
    (he : ∀ x : Spin, 0 < x.1 → g x = a * P (node v x) + B * Q (node v x)) :
    Integrable g (spinLaw γ) ∧ (∫ x, g x ∂spinLaw γ) =
      a * rayAverage γ P v + B * rayAverage γ Q v := by
  have he' : g =ᵐ[spinLaw γ] fun x => a * sample P v x + B * sample Q v x :=
    (spinLaw_pos γ).mono he
  have hi := hP.const_mul a
  have hj := hQ.const_mul B
  refine ⟨(hi.add hj).congr he'.symm,?_⟩
  rw [integral_congr_ae he',integral_add hi hj,integral_const_mul,integral_const_mul]
  rfl

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
