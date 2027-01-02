import FengWangKac.BoltzmannLandingPayment

/-! # Exterior pressure absorbs the return to a large weighted maximum -/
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

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ Z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ Z₁ Z₂ r₁ : ℝ}
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o Z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem far_payment (hl : 0 < l) (hD : 0 < D) (hG : 1 ≤ G) (hj : 0 < J)
    (hM : 0 ≤ M) (hm : m ≤ M) (hE : 0 ≤ E) (hz : 0 < Z) (hu : Z ≤ 1)
    (hP : 0 < P) (hU : P ≤ U)
    (h : Margin l D G ν₀ κ B X) (ht : X/J^2*M ≤ Z*E) :
    Z*((netCost D G ν₀/J^2*m - damp l ν₀*E)*U) +
      (1+response l D G ν₀ κ B)*(P/J^2)*M ≤ -(damp l ν₀/4*P*(Z*E)) := by
  have hc := damp_pos hl ν₀
  have hn : 0 ≤ netCost D G ν₀ := by unfold netCost frozenCost; positivity
  have he := ht.trans (mul_le_of_le_one_left hE hu)
  have h₁ : netCost D G ν₀/J^2*m ≤ damp l ν₀/2*E := by
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ netCost D G ν₀/J^2)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h.fee (sq_nonneg J)) hM).trans ?_
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have h₂ := mul_le_mul_of_nonpos_left hU (show
    netCost D G ν₀/J^2*m - damp l ν₀*E ≤ 0 by linarith only [h₁,mul_nonneg hc.le hE])
  have h₃ : (1+response l D G ν₀ κ B)*(P/J^2)*M ≤ damp l ν₀/4*P*(Z*E) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.shell
      (by positivity : 0 ≤ P/J^2)) hM).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ damp l ν₀/4*P))
    ring
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ hz.le,
    mul_le_mul_of_nonneg_left h₁ (mul_pos hz hP).le]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
