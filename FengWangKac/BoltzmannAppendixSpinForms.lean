import FengWangKac.BoltzmannAppendixNodeContact

/-! # Integrable contact forms and their identities at a single angle -/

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

def firstAverage (f : Velocity → ℝ) (γ K : ℝ) (v ξ : Velocity) (θ : ℝ) :=
  ∫ x, firstForm f γ K v ξ θ x ∂spinLaw γ

def secondAverage (f : Velocity → ℝ) (γ K : ℝ) (v ξ η : Velocity) (θ : ℝ) :=
  ∫ x, secondForm f γ K v ξ η θ x ∂spinLaw γ

theorem first_average (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hθ : FoldAngle θ) :
    Integrable (firstForm f γ K v ξ θ) (spinLaw γ) ∧
    firstAverage f γ K v ξ θ =
      testWeight (2*slope f v ξ / K) (slope f v ξ) f v * rayAverage γ (scattering f θ) v +
      (2*slope f v ξ / K / f v) * rayAverage γ (fixed (scattering f θ) ξ) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h := scattering_decay hf.smooth hj hθ
  rw [h.first_transfer (scattering_zero f θ) hγ v hξ]
  exact rayAggregate γ v (h.integrable hγ v) (h.moving_int (scattering_zero f θ) hγ v hξ)
    (fun _ hx => first_at_node hf.smooth hf.density.pos γ K v ξ θ hx)

theorem second_average (hf : Datum f C s L) (hγ : VerySoft γ)
    (K : ℝ) (v : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hθ : FoldAngle θ) :
    Integrable (secondForm f γ K v ξ η θ) (spinLaw γ) ∧
    secondAverage f γ K v ξ η θ =
      testWeight K⁻¹ (bend f v ξ η) f v * rayAverage γ (scattering f θ) v +
      (K⁻¹ / f v) * rayAverage γ (fixed (fixed (scattering f θ) η) ξ) v := by
  obtain ⟨M,hj⟩ := datum_jet hf
  have h := scattering_decay hf.smooth hj hθ
  have hz := scattering_zero f θ
  have hflat := scattering_flat hf.smooth θ
  rw [h.second_transfer hz hflat hγ v hξ hη]
  exact rayAggregate γ v (h.integrable hγ v) (h.twice_moving_int hz hflat hγ v hξ hη)
    (fun _ hx => second_at_node hf.smooth hf.density.pos γ K v ξ η θ hx)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
