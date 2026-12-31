import FengWangKac.BoltzmannHSEaqDrift

/-! # Frozen far-field contact inequality at an unweighted maximizing center -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen
/-- The constants are independent of the slice, the contact point, the
kinetic exponent and all four scale parameters. -/
def Estimate (b : Angular) (ν₀ κ B c C : ℝ) : Prop :=
  ∀ {γ : ℝ} {f ψ : Velocity → ℝ} {x : Velocity} {X Z K A L r P : ℝ},
    VerySoft γ → Density f → Probe r ψ →
    (∀ y, sample ψ f y ≤ sample ψ f x) →
    Z = sample ψ f x → 0 ≤ Z → X = 1+‖x‖ →
    (∀ᵐ w ∂volume, ‖w‖ ≤ 10 → κ ≤ f w) →
    (∀ y, ∀ a ≥ (1:ℝ), (∫ v in closedBall y (a*r), f v) ≤ B*a^3*Z) →
    1 ≤ K → 16*X*K ≤ A → 16*A ≤ L → 16*L*r ≤ 1 →
    (∫ w in (closedBall x (L*r))ᶜ, ‖x-w‖^(γ+ν₀)*f w) ≤ P →
    Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law →
    r^ν₀ * (∫ e in {e : Event | L*r < ‖x-e.1.2‖},
      product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) +
      c/X^3 * K^(-ν₀)*Z ≤ C*(A^5/L+A^(-ν₀))*Z*P +
        C*K^(-3-ν₀)*(∫ v in closedBall x (32*X*K*r), f v)

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
