import FengWangKac.BoltzmannWindowMassParameters

/-! # A quantitative negative upper derivative at a possible violation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

theorem Params.steep (h : Params b γ ν₀ l κ j Q R C η δ)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 ≤ t) (ha : Ready (u t) γ R)
    (hr : 0 < r) (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d ≤ r)
    (hh : ∀ a ∈ Icc d r, Small (u t) κ j δ a)
    (hM : 0 < M) (he : M*d^3 = η*d^κ) (hf : (r/2)^γ ≤ C*d^(-ν₀))
    (hX : 0 < X) (hh' : tail (M/2) (u t) ≤ X*(M/2)^(1-Q))
    (hz : X*M^(1-Q) ≤ tail M (u t)) :
    applyGate M (u t) (flux b γ (u t)) <
      -(b.betaTwo*(3*C*d^(-ν₀))*(X*M^(1-Q))) := by
  have hp := h.positive
  have hw := hd.1
  by_contra! hv
  have hi := loss_bound ha.density S.soft h.scale h.weight hp h.distant hr hw hh hM he h.near hf
  have hu := CriticalTail.pay hl ht hM hX (by positivity) hi hh' hv
  have hx := hh d (left_mem_Icc.mpr hd')
  have hn := hx.loss ha hb h.weight h.match_order hd hM he h.width hu
  have hj := reserve_pos ha.radius hb.lower_pos ν₀
  have h₁ := mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ reserve R l ν₀ * d^(-ν₀))
  have h₂ := mul_lt_mul_of_pos_right h.absorb (by positivity : 0 < d^(-ν₀)*(X*M^(1-Q)))
  linarith only [h₁,hn,h₂]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
