import FengWangKac.BoltzmannFixedBallMotion
import FengWangKac.BoltzmannFixedBallLocate

/-! # Persistence in a fixed ball up to a prescribed pressure cost -/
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
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

theorem stay (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hr : 0 < r) (hs : 0 ≤ s) (ht : s ≤ t)
    (hK : 1 ≤ K) (hm : ∀ z ∈ Icc s t, Adaptive.Growth (u z) κ (1024*K) r)
    (hC : Slope 3 C) (hH : Tilt 3 H)
    (hx : K*r^κ/2 < sample (CapMass.cap r) (u t) y)
    (hδ : charge γ G H C ν₀ * δ ≤ 1/4)
    (hi : (∫ z in Ioc s t, K+pressure (u z) r κ y) ≤ δ*r^ν₀) :
    K*r^κ/4 < ∫ v in closedBall y (reach*r), u s v := by
  have hh : K*r^κ/2 < evolution 3 (512*r) r y u t := hx.trans_le
    (centered (hl.density _ (hs.trans ht)) (by positivity : 0 < 512*r) hr
      (by norm_num : 1 ≤ 3) y)
  have hp := charge_pos S.soft hg.size H C ν₀
  have h₁ := (travel hl hb hg hν hk hu he hr hs ht hK hm hC hH y).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ K*r^κ*r^ν₀)
  apply capture hr hK (hm _ (left_mem_Icc.mpr ht))
  change K*r^κ/4 < evolution 3 (512*r) r y u s
  apply lt_of_mul_lt_mul_left _ (Real.rpow_nonneg hr.le ν₀)
  linarith only [h₁,h₂,mul_lt_mul_of_pos_left hh (Real.rpow_pos_of_pos hr ν₀)]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
