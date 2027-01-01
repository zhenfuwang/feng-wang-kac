import FengWangKac.BoltzmannCriticalBandPowers

/-! # Uniform absorption for a vanishing cap threshold -/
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

theorem Aperture.scales (h : Aperture P ν₀ j a ℓ q m) (hν : 0 < ν₀) (G H K : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Scales G H K ν₀ (ρ^(-j)) (ρ^(2:ℝ)) (ρ^(-a)) (ρ^(-ℓ))
      (ρ^(-q)) (ρ^m) := by
  have ha := h.ratio.trans h.large
  have hm : 0 < m := by linarith [h.delay,mul_pos h.ratio hν]
  have h₁ := (Power.const 2).small (δ := -a) (by linarith)
  have h₂ := ((Power.const 2).mul (Power.base (-j))).small (δ := -a)
    (by linarith [h.large])
  have h₃ := ((Power.const 16).mul (Power.base (-a))).small (δ := -ℓ)
    (by linarith [h.split])
  have h₄ := ((Power.const 16).mul (Power.base (-ℓ))).small (δ := -q)
    (by linarith [h.width])
  have h₅ := ((Power.const 2).mul (Power.base m)).small (δ := j*ν₀+2)
    (by linarith only [h.delay])
  filter_upwards [self_mem_nhdsWithin,h₁.unit,h₂.unit,h₃.unit,h₄.unit,h₅.unit,
    (h.fee G H K).unit] with ρ hr h₁' h₂' h₃' h₄' h₅' hf
  have hh := mem_Ioi.mp hr
  refine ⟨h₁',h₂',h₃',h₄',Real.rpow_pos_of_pos hh _,?_⟩
  rw [← Real.rpow_mul hh.le,neg_mul_neg,← Real.rpow_add hh]
  linarith only [hf,h₅']

def degree (ℓ m q : ℝ) := 6*ℓ+m+2+3*q+1

theorem Aperture.degree_pos (h : Aperture P ν₀ j a ℓ q m) (hν : 0 < ν₀) :
    0 < degree ℓ m q := by
  unfold degree
  linarith only [h.ratio,h.large,h.delay,h.split,h.width,mul_pos h.ratio hν]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
