import FengWangKac.BoltzmannLandingCover
import FengWangKac.BoltzmannLandingNearby

/-! # Decay of the mass of a narrow bicone in one high pressure layer -/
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

open RadialPressure

theorem Profile.annulus (h : Profile u s T κ Z V H)
    (ht : t ∈ Icc s T) (hf : Density (u t)) (hk : 0 < κ)
    (hz : 1 ≤ Z) (hv : 0 ≤ V) (hθ : θ = 1/(16*Z)) (hR : 0 < R)
    (hp : 3^κ*H ≤ pressure (u t) R κ x) (e : Direction) :
    (∫ w in shell x e θ R, u t w) ≤
      17*81*Z*V * guard (u t) x R := by
  have hz' := zero_lt_one.trans_le hz
  refine (cover_sum hf hR hz' hθ x e).trans ?_
  have h₀ : ∀ i ∈ sites Z, mass (u t) (center x e R Z i) (R/Z/2) ≤
      V*(81*guard (u t) x R) := by
    intro i hi
    have hc := center_close hR hz' hi x e
    exact (h t ht R hR _ (high_move hf hR hk hc hp)).trans
      (mul_le_mul_of_nonneg_left (guard_move hf hR hc) hv)
  refine (Finset.sum_le_sum h₀).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hn := guard_nn hf hR x
  exact (mul_le_mul_of_nonneg_right (sites_count hz) (by positivity :
    0 ≤ V*(81*guard (u t) x R))).trans_eq (by ring)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
