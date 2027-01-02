import FengWangKac.BoltzmannFarDecayAway

/-! # A far collision estimate at selected scales -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

/-- Estimate on far collisions used in the induction over radii.
The angular scale and the cutoff radius can be selected before supplying
the estimate. This allows the collision partners to depend on the slice. -/
def Damping (b : Angular) (γ ν₀ G l c₀ : ℝ) (f : Velocity → ℝ) (K L r : ℝ) : Prop :=
  ∀ ⦃ψ : Velocity → ℝ⦄ ⦃Z X κ α J Z₁ C E U B : ℝ⦄ ⦃x : Velocity⦄,
    (VerySoft γ) → (Density f) →
    (Probe r ψ) →
    (Z = sample ψ f x) → (0 ≤ Z) → (X = 1+‖x‖) →
    (κ = -(γ+ν₀)) → (0 < κ) → (6*α = ν₀) →
    (∀ A ∈ Icc J Z₁, Allowance ψ f x r A (Z₁^3) (C*E) E U) →
    (0 ≤ C) → (U ≤ E*Z₁^ν₀) →
    (1 ≤ K) → (16*X*K ≤ J) → (J ≤ Z₁) → (Z₁^6*r = 1) →
    (16*L*r ≤ 1) →
    ((∫ v in closedBall x (32*X*K*r), f v) ≤ 2*E) →
    (1 ≤ B) → (CapMass.Growth f (L*r) B κ) → (L = J^6) →
    (Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) →
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) +
      (c₀/8^3*negative (l/2) ν₀)/X^3 * K^(-ν₀) * Z ≤
      factor G C * E * (toll B κ α * L^(-α)) + c₀/8^3*G*blurCharge * K^(-3-ν₀) * (2*E)

theorem reservoir_damping (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hu : ν₀ < 1) (hc : 0 < c₀) (hw : Reservoir f c₀) (K L r : ℝ) :
    Damping b γ ν₀ G l c₀ f K L r := by
  intro ψ Z X κ α J Z₁ C E U B x hγ hf hp hZ hZ' hX
    he hk ha hi hC hu' hK hJ hz hz' hlr hW hB hP hl hint
  exact away hb hg hu hc hγ hf hp hZ hZ' hX hw he hk ha hi hC hu' hK hJ hz hz'
    hlr hW hB hP hl hint

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
