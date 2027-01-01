import FengWangKac.BoltzmannFarDecayChaos
import FengWangKac.BoltzmannWeakNeighborhoodPowers

/-! # Uniform estimates for collision costs on a closed exponent range -/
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
namespace KineticBand
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}

open Appendix.ClassicalUpgrade.HigherOrder

theorem shells_le (h : κ ≤ κ₀) (hn : 0 < α) :
    Morrey.shells κ α ≤ Morrey.shells κ₀ α :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two h)
    (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hn.le)))

theorem cooling_le (h₀ : VerySoft γ₀) (hγ : VerySoft γ) (hg : γ₀ ≤ γ)
    (h : κ ≤ κ₀) (hn : 0 < ν₀) (hB : 1 ≤ B) :
    SharpCooling.cost γ κ ν₀ B ≤ SharpCooling.cost γ₀ κ₀ ν₀ B :=
  add_le_add (add_le_add
    (integral_mono hγ.localPower_integrable h₀.localPower_integrable (Stability.local_le hγ hg))
    (mul_le_mul_of_nonneg_right (shells_le h hn) (zero_le_one.trans hB)))
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hg)

theorem near_le (h₀ : VerySoft γ₀) (hg : γ₀ ≤ γ) (hG : 0 ≤ G) :
    CapMass.nearCost γ G ≤ CapMass.nearCost γ₀ G := by
  have h₁ : (1/8:ℝ)^(γ+1) ≤ (1/8:ℝ)^(γ₀+1) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h₂ : (1/4:ℝ)^(γ+1) ≤ (1/4:ℝ)^(γ₀+1) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h₃ : (1/2:ℝ)^(γ+3) ≤ (1/2:ℝ)^(γ₀+3) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h₄ : 0 < 1-(1/2:ℝ)^(γ₀+3) := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith only [h₀.1]))
  unfold CapMass.nearCost CapMass.slowCost CapMass.shellCost series
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ hG) (by positivity))
  exact (div_le_div_of_nonneg_left (by positivity) h₄ (sub_le_sub_left h₃ 1)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hG) (by positivity)) h₄.le)

end KineticBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
