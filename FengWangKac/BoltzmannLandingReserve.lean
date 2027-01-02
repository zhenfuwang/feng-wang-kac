import FengWangKac.BoltzmannLandingWeight
import FengWangKac.BoltzmannLandingDrop

/-! # A nonnegative telescoping quantity for summing the mass envelopes -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

def reserve (f : Velocity → ℝ) (x : Velocity) (κ r : ℝ) :=
  pressure f r κ x + pressure f (2*r) κ x - weight f x κ r/32

theorem reserve_nn (hf : Density f) (hr : 0 < r) (hk : 0 < κ) (hu : κ ≤ 3)
    (x : Velocity) : 0 ≤ reserve f x κ r := by
  unfold reserve
  linarith only [weight_le hf hr hk hu x,pressure_nn hf r κ x,pressure_nn hf (2*r) κ x]

theorem reserve_le (hf : Density f) (hr : 0 < r) (hk : 0 < κ)
    (x : Velocity) : reserve f x κ r ≤ 2*pressure f r κ x := by
  unfold reserve
  linarith only [decreasing hf hk hr (show r ≤ 2*r by linarith) x,weight_nn hf hr x κ]

theorem spend (hf : Density f) (hr : 0 < r) (hk : 2 ≤ κ) (hu : κ ≤ 3) (x : Velocity) :
    weight f x κ r/32 ≤ reserve f x κ r - reserve f x κ (2*r) := by
  unfold reserve
  linarith only [decreasing hf (show 0 < κ by linarith) hr (show r ≤ 2*r by linarith) x,
    price_drop hf hr hk hu x,weight_double hf hr hu x]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
