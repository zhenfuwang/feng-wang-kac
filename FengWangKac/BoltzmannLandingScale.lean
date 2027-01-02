import FengWangKac.BoltzmannLandingTransfer

/-! # Scaling the freezing and translation errors with the grazing radius -/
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

theorem unit_scale (hq : 0 < q) (hd : 0 < d) (γ ν₀ : ℝ) :
    q^ν₀ * d^γ * (q/d)^(-ν₀) = d^(γ+ν₀) := by
  rw [Real.div_rpow hq.le hd.le,Real.rpow_neg hq.le,Real.rpow_neg hd.le,Real.rpow_add hd]
  field_simp

theorem short_scale (hq : 0 < q) (hd : 0 < d) (γ ν₀ : ℝ) :
    q^ν₀*d^γ*(8*q/d)^(1-ν₀) = (8:ℝ)^(1-ν₀)*(q/d)*d^(γ+ν₀) := by
  rw [mul_div_assoc,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity),
    show 1-ν₀ = -ν₀+1 by ring,Real.rpow_add_one (by positivity : q/d ≠ 0)]
  rw [← unit_scale hq hd]
  ring

def frozenCost (G ν₀ : ℝ) := 11264*8*G*8^(1-ν₀)

theorem freeze_scale (hr : 0 < r) (hj : 0 < J) (hd : J^4*r ≤ d)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hG : 0 ≤ G) (γ ν₀ : ℝ) :
    (J*r)^ν₀*(F*(M*(11264*(8*J)*d^γ)*(G*(8*J*r/d)^(1-ν₀)))) ≤
      frozenCost G ν₀/J^2*M*(d^(γ+ν₀)*F) := by
  have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hh : J*(J*r/d) ≤ 1/J^2 := by
    field_simp
    linarith only [hd]
  rw [show 8*J*r = 8*(J*r) by ring]
  calc
    _ = F*M*(11264*8*G)*J*((J*r)^ν₀*d^γ*(8*(J*r)/d)^(1-ν₀)) := by ring
    _ = frozenCost G ν₀*M*(d^(γ+ν₀)*F)*(J*(J*r/d)) := by
      rw [short_scale (mul_pos hj hr) hd₀]
      unfold frozenCost
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by unfold frozenCost; positivity)).trans_eq (by ring)

theorem tilt_scale (hr : 0 < r) (hj : 0 < J) (hd : 0 < d) (hQ : 0 < Q)
    (γ ν₀ H F G : ℝ) :
    (J*r)^ν₀*(F*d^γ*(H/(Q*r)*d)*(G*(8*J*r/d)^(1-ν₀))) =
      H*G*8^(1-ν₀)*(J/Q)*(d^(γ+ν₀)*F) := by
  rw [show 8*J*r = 8*(J*r) by ring]
  calc
    _ = F*(H/(Q*r)*d)*G*((J*r)^ν₀*d^γ*(8*(J*r)/d)^(1-ν₀)) := by ring
    _ = _ := by
      rw [short_scale (mul_pos hj hr) hd]
      field_simp

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
