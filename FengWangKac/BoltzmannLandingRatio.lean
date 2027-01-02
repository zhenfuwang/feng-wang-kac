import FengWangKac.BoltzmannLandingDensity

/-! # Cancellation of the collision speed and of the singular angle in the target ratio -/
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

def cost (l D ν₀ : ℝ) :=
  D * (12*16*64*128^2) * (2*64*8^ν₀*polarConstant l ν₀)

theorem cost_pos (hl : 0 < l) (hD : 0 < D) (ν₀ : ℝ) : 0 < cost l D ν₀ := by
  have hp := polarConstant_pos hl ν₀
  unfold cost
  positivity

theorem ratio (ht : 0 < t) (hr : 0 < r) (ha : 0 < a) (hd : 0 < d)
    (hD : 0 < D) (ν₀ : ℝ) (l : ℝ)
    (h : π/64*((a/d)/128)^2 ≤
      (2*(polarConstant l ν₀ * (2*t)^2 * (2*t)^ν₀))*Y) :
    D*(t/4)^(-2-ν₀)*(12*π*(4*r/d)^2) ≤ cost l D ν₀ * (r/a)^2 * Y := by
  have he : (t/4)^(-2-ν₀)*(2*t)^2*(2*t)^ν₀ = 64*8^ν₀ := by
    rw [show 2*t = 8*(t/4) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity),
      mul_pow,← Real.rpow_two (t/4)]
    have hp : 0 < t/4 := by positivity
    rw [show -2-ν₀ = -(2+ν₀) by ring,Real.rpow_neg hp.le,Real.rpow_add hp]
    field_simp
    ring
  have hv := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ D*(t/4)^(-2-ν₀)*(12*16*64*128^2)*(r/a)^2)
  refine le_trans (le_of_eq ?_) (hv.trans_eq ?_)
  · field_simp
    ring
  unfold cost
  rw [mul_assoc 2 64,← he]
  ring

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
