import FengWangKac.BoltzmannCriticalBandExpansion

/-! # Contact parameters uniform along the prescribed velocity scale -/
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

variable {w₀ : Indices γ₁ ν₀}

theorem Margin.tune (h : Margin w₀ κ μ θ) (hc : 0 < c₀) (hl : 0 < l)
    (hδ : 0 < δ) (hp : 0 < P) (N H C G : ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Parameters w₀.n κ ν₀ N H C G c₀ (P*ρ^(-μ))
      (3*ρ^(-θ)) (δ*ρ^μ) (rate c₀ l ν₀ (3*ρ^(-θ))) (ρ^w₀.m)
      (ρ^(-1:ℝ)) (ρ^(-w₀.k)) (ρ^(-w₀.j)) (ρ^(-w₀.ℓ)) (ρ^(-w₀.q)) := by
  have hd := rate_pos hc hl (by norm_num : (1:ℝ) ≤ 3) ν₀
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,h.geometry,h.error_le N H C G c₀ P hd,
    h.loss.localize P,h.attenuation hd hδ hp] with ρ hr hg he hl' ha
  rw [rate_scale hr.1]
  refine ⟨hg,?_,Real.rpow_pos_of_pos hr.1 _,he,hl',ha⟩
  rw [Real.rpow_neg hr.1.le,Real.rpow_one]
  exact (one_lt_inv₀ hr.1).mpr hr.2

theorem Margin.spatial (h : Margin w₀ κ μ θ) (hM : 1 ≤ M) (hb : 1 ≤ B₀)
    (hr : ρ ∈ Ioc (0:ℝ) 1) :
    (2:ℝ)^κ * (B₀*(1+ρ^(-μ))) + factor κ M (power w₀ μ)*
        (ρ^(-w₀.q)*ρ^(-1:ℝ))^(power w₀ μ) ≤
      (M+(2:ℝ)^κ*(B₀*2)+factor κ M (power w₀ μ))*ρ^(-μ) := by
  have hu : 1 ≤ ρ^(-μ) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_nonpos.mpr h.positive.le))
  rw [transport_cost w₀ hr.1]
  have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) κ) (zero_le_one.trans hb))
  linarith only [h₁,mul_nonneg (zero_le_one.trans hM) (zero_le_one.trans hu)]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
