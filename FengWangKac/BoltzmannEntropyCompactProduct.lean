import FengWangKac.BoltzmannEntropyCompactLarge

/-! # A product inequality for the angular gain multiplier -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem scalar (X Y P Q : ℝ) :
    4*P*Q*(X*Y) ≤ 4*P^2*X^2 + Q^2*Y^2 := by
  nlinarith only [sq_nonneg (2*P*X-Q*Y)]

def cross (μ μ' : Measure Velocity) (z ζ : Velocity) :=
  ‖wave ζ z-1‖ * ‖fourier μ ζ‖ * ‖fourier μ' ζ‖

def minor (b : Angular) (μ : Measure Velocity) (ζ : Velocity) :=
  ∫ σ, energy μ (splitFreq ζ σ).2 ∂angleLaw b (incoming (ζ,0))

theorem product_bound [IsProbabilityMeasure μ] (hb : b.Cutoff)
    (ζ z : Velocity) (hd : 0 < δ) :
    4*δ*cross μ (gainLaw b μ μ) z ζ ≤
      4*δ^2 * large b (energy μ) ζ +
      (‖wave ζ z-1‖ * ‖fourier μ ζ‖)^2 * minor b μ ζ := by
  let X := splitProduct (fourier μ) (fourier μ) ζ
  let Q := ‖wave ζ z-1‖ * ‖fourier μ ζ‖
  let e := incoming (ζ,0)
  let ρ := angleLaw b e
  have hp := fourier_continuous (μ := μ)
  have hX : Integrable X ρ := angle_integrable hb _
    ((hp.comp (split_continuous ζ).fst).mul (hp.comp (split_continuous ζ).snd))
  have hi := angle_integrable hb e ((energy_cont (μ := μ)).comp (split_continuous ζ).fst)
  have hj := angle_integrable hb e ((energy_cont (μ := μ)).comp (split_continuous ζ).snd)
  change Integrable (fun σ => energy μ (splitFreq ζ σ).1) ρ at hi
  change Integrable (fun σ => energy μ (splitFreq ζ σ).2) ρ at hj
  have he : (∫ σ, 4*δ*Q * ‖X σ‖ ∂ρ) ≤
      ∫ σ, 4*δ^2 * energy μ (splitFreq ζ σ).1 + Q^2 * energy μ (splitFreq ζ σ).2 ∂ρ := by
    refine integral_mono (hX.norm.const_mul _) ((hi.const_mul _).add (hj.const_mul _))
      (fun σ => ?_)
    dsimp only [X,splitProduct,energy]
    rw [norm_mul]
    exact scalar _ _ _ _
  rw [integral_const_mul,integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,
    integral_const_mul] at he
  rw [cross,fourier_gain hb,← mul_assoc]
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm X) (by positivity)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
