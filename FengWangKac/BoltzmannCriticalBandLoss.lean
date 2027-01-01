import FengWangKac.BoltzmannCriticalBandSpatial

/-! # Room in the scale exponents for a slowly growing pressure bound -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

structure Loss (w : Indices γ₁ ν₀) (κ μ : ℝ) : Prop where
  positive : 0 < μ
  space : κ + 2*μ < γ₁
  time : w.k*ν₀ + μ < ν₀

theorem loss (w : Indices γ₁ ν₀) (hk : κ < γ₁) (hν : 0 < ν₀) :
    ∃ μ, Loss w κ μ := by
  have hh := mul_lt_of_lt_one_left hν w.band.2
  obtain ⟨μ,hμ,h⟩ := exists_between (show 0 < min ((γ₁-κ)/2) (ν₀-w.k*ν₀) by
    exact lt_min (by linarith) (by linarith))
  rw [lt_min_iff] at h
  exact ⟨μ,hμ,by linarith [h.1],by linarith [h.2]⟩

variable {w₀ : Indices γ₁ ν₀}

def power (w₀ : Indices γ₁ ν₀) (μ : ℝ) := μ/(w₀.q+1)

theorem Loss.power_pos (h : Loss w₀ κ μ) : 0 < power w₀ μ :=
  div_pos h.positive (by linarith [w₀.aperture,w₀.split,w₀.spread])

theorem transport_cost (w₀ : Indices γ₁ ν₀) (hρ : 0 < ρ) (μ : ℝ) :
    (ρ^(-w₀.q)*ρ^(-1:ℝ))^(power w₀ μ) = ρ^(-μ) := by
  have hq : 0 < w₀.q+1 := by linarith [w₀.aperture,w₀.split,w₀.spread]
  rw [← Real.rpow_add hρ,← Real.rpow_mul hρ.le,power,
    show -w₀.q + -1 = -(w₀.q+1) by ring,neg_mul,mul_div_cancel₀ _ hq.ne']

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
