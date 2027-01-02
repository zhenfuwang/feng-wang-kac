import FengWangKac.BoltzmannLandingGuard

/-! # Scaling the coarse budget relative to a prescribed pressure -/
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

def fixed (γ G ν₀ κ K A : ℝ) := G*invCost K κ (-(γ+1))*(2*A)^(1-ν₀)

def coefficient (γ G ν₀ κ K : ℝ) := fixed γ G ν₀ κ K 1 + G*2^κ

theorem fixed_nn (hG : 1 ≤ G) (hK : 1 ≤ K) (hν : ν₀ < 1)
    (he : κ = -(γ+ν₀)) (hA : 0 ≤ A) : 0 ≤ fixed γ G ν₀ κ K A := by
  have h := invCost_nn (by linarith : 0 ≤ K) (by linarith : -(γ+1) < κ)
  unfold fixed
  positivity

theorem coefficient_nn (hG : 1 ≤ G) (hK : 1 ≤ K) (hν : ν₀ < 1) (he : κ = -(γ+ν₀)) :
    0 ≤ coefficient γ G ν₀ κ K := add_nonneg (fixed_nn hG hK hν he zero_le_one) (by positivity)

theorem scaled_rate (hq : 0 < q) (hA : 0 < A) (hR : R = A*q)
    (γ G ν₀ κ K P : ℝ) :
    q^ν₀ * rate γ G ν₀ κ K R q P = fixed γ G ν₀ κ K A + G*2^κ*P := by
  rw [hR,rate,fixed,← mul_assoc (2:ℝ) A q,
    Real.mul_rpow (by positivity : 0 ≤ 2*A) hq.le,Real.rpow_sub hq,Real.rpow_one,
    Real.rpow_neg hq.le]
  field_simp

theorem motion_lower (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1) (hR : 0 < R)
    (hm : Mass f κ K) (hi : Integrable (test f x R) (full b γ).law) :
    -CapMass.motion b γ f x R ≤
      (coefficient γ G ν₀ κ K*(1+pressure f R κ x)/R^ν₀) * mass f x R := by
  have h₁ := (integral_nonneg (bill_nonneg hg hγ hk he hR hR le_rfl hm.density x)).trans
    (bill_expected hg hγ hk he hν hR hR hm hi).le
  refine (neg_le_iff_add_nonneg.mpr ?_ : -CapMass.motion b γ f x R ≤
    rate γ G ν₀ κ K R R (pressure f R κ x)*mass f x R).trans ?_
  · linarith only [h₁]
  · refine mul_le_mul_of_nonneg_right ?_ (mass_nn hm.density _ _)
    rw [le_div_iff₀ (by positivity),mul_comm,scaled_rate hR one_pos (one_mul R).symm,coefficient]
    have hG := hg.size
    linarith only [mul_nonneg (fixed_nn hG hm.bound hν he zero_le_one)
      (pressure_nn hm.density R κ x),show 0 ≤ G*2^κ by positivity]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
