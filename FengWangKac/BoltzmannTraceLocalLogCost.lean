import FengWangKac.BoltzmannTraceLocalLogRadius

/-! # Polynomial cost in the logarithm of the tested radius -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

variable (p₀ : Plan κ ν₀)

def depth (p₀ : Plan κ ν₀) := 2*p₀.w.q*p₀.w.n+p₀.μ+p₀.w.m+2

theorem depth_gt : 1 < depth p₀ := by
  have hq : 0 < p₀.w.q := by linarith [p₀.w.spread,p₀.w.split,p₀.w.aperture]
  have hn : 0 ≤ 2*p₀.w.q*p₀.w.n := by positivity
  unfold depth
  linarith only [hn,p₀.w.scale,p₀.margin.positive]

def count (p₀ : Plan κ ν₀) (ρ : ℝ) :=
  price p₀.w.n (ρ^(-p₀.w.q))*ρ^(-p₀.μ)/(ρ^p₀.w.m*(4:ℝ)^κ)

theorem cost :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      (count p₀ ρ+1)*ρ^(-1:ℝ) + 4 + (p₀.w.q+3)*ρ^(-1:ℝ) ≤ ρ^(-depth p₀) := by
  let w := p₀.w
  have hh := depth_gt p₀
  have h₀ := ((((Power.base (-w.q)).pow 2).pow w.n).mul
    (Power.const ((48:ℝ)^w.n))).mul (Power.const 2)
  have h₁ := (((h₀.mul (Power.base (-p₀.μ))).div
    ((Power.base w.m).mul (Power.const ((4:ℝ)^κ)))).mul (Power.base (-1))).small
    (δ := -depth p₀) (by unfold w depth; push_cast; linarith)
  have h₂ := ((Power.const 1).mul (Power.base (-1))).small (δ := -depth p₀) (by linarith)
  have h₃ := (Power.const 4).small (δ := -depth p₀) (by linarith)
  have h₄ := ((Power.const (w.q+3)).mul (Power.base (-1))).small (δ := -depth p₀) (by linarith)
  simpa only [count,price,add_mul,w] using (((h₁.add h₂).add h₃).add h₄).unit

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
