import FengWangKac.BoltzmannAngularPressureRegular
import FengWangKac.BoltzmannTransverseMassDirectional

/-! # The angular separation power needed at the critical mass exponent -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

def price := 36*16*Transverse.stripCost/Transverse.unitVol
theorem price_pos : 0 < price := by
  have := Transverse.unitVol_pos
  have := Transverse.strip_pos
  unfold price
  positivity

theorem choose (hK : 1 ≤ K) (hη : 0 < η) (κ : ℝ) :
    ∃ b₀ > (0:ℝ), ∃ μ > (0:ℝ), ∀ J ≥ (1:ℝ), ∀ r > (0:ℝ),
      (K*32^κ * J^κ*r^κ)/(b₀*J^(κ-2)) +
        b₀*J^(κ-2) * (36*4^0*(16*Transverse.stripCost*(μ*J^(3-κ)))/Transverse.unitVol) *
        J * (K*r^κ) ≤ η*J^2*r^κ := by
  let b₀ := 2*(K*32^κ)/η
  have hb : 0 < b₀ := by unfold b₀; positivity
  have hp := price_pos
  let μ := η/(2*b₀*price*K)
  have hμ : 0 < μ := by unfold μ; positivity
  refine ⟨b₀,hb,μ,hμ,fun J hJ r hr => ?_⟩
  have hj := one_pos.trans_le hJ
  have h₁ : (K*32^κ * J^κ*r^κ)/(b₀*J^(κ-2)) = η*J^2*r^κ/2 := by
    rw [Real.rpow_sub hj,Real.rpow_ofNat]
    unfold b₀
    field_simp
  have h₂ : b₀*J^(κ-2) * (36*4^0*(16*Transverse.stripCost*(μ*J^(3-κ)))/Transverse.unitVol) *
      J * (K*r^κ) = η*J^2*r^κ/2 := by
    have ht := Transverse.strip_pos
    have hu := Transverse.unitVol_pos
    rw [Real.rpow_sub hj,Real.rpow_sub hj,Real.rpow_ofNat,Real.rpow_ofNat]
    unfold μ price
    field_simp
  rw [h₁,h₂,add_halves]

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
