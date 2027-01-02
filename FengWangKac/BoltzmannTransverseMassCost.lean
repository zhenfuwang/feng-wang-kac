import FengWangKac.BoltzmannTransverseMassSection

/-! # Dependence of the incidence estimate on the velocity radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

theorem incidence_pos (hD : 1 ≤ D) (hB : 0 < B) (hj : 2 < j) :
    0 < incidenceCost D B j := by
  have hs := strip_pos
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (sub_pos.mpr hj))
  unfold incidenceCost price charge stepCost tubeCost
  positivity

theorem incidence_mul (hD : 1 ≤ D) (hX : 1 ≤ X) (B j : ℝ) :
    incidenceCost (D*X) B j ≤ X^2*incidenceCost D B j := by
  have hs := strip_pos
  have h : charge (D*X) B j = X*charge D B j := by
    unfold charge stepCost tubeCost
    ring
  rw [incidenceCost,incidenceCost,price,price,h]
  linarith only [mul_nonneg (show 0 ≤ stripCost*D*X by positivity) (sub_nonneg.mpr hX)]

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
