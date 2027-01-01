import FengWangKac.BoltzmannTraceLocalRegion

/-! # Paying the velocity weight by a power of the pressure budget -/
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
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

theorem weight_cost (h : θ*n + μ*m < F) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), (2*ρ^(-θ))^n * ρ^F ≤ ε/(ρ^(-μ))^m := by
  have h₁ := ((((Power.const 2).mul (Power.base (-θ))).pow n).mul (Power.base F)).mul
    (Power.nested (-μ) m)
  have h₂ := h₁.small (δ := 0) (by linarith)
  filter_upwards [self_mem_nhdsWithin,h₂ ε hε] with ρ hr hh
  have hr' := mem_Ioi.mp hr
  rw [le_div_iff₀ (by positivity)]
  simpa only [Real.rpow_zero,mul_one] using hh

theorem reparametrize (hθ : 0 < θ) (hρ : 0 < ρ) (hy : ρ^(-θ) ≤ bracket y) :
    ∃ z ∈ Ioc (0:ℝ) ρ, bracket y = z^(-θ) := by
  have hb := bracket_pos y
  have he : (-1/θ)* -θ = 1 := by field_simp
  have h₂ : bracket y^(-1/θ) ≤ ρ := by
    have h' := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hρ _) hy
      (show -1/θ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
    rwa [← Real.rpow_mul hρ.le,mul_comm (-θ),he,Real.rpow_one] at h'
  refine ⟨_,⟨by positivity,h₂⟩,?_⟩
  rw [← Real.rpow_mul hb.le,he,Real.rpow_one]

theorem weight_at (hμ : 0 < μ) (hm : 0 < m) (hε : 0 < ε)
    (hr : 0 < r) (hf : Density f) (hz : z₀ ∈ Ioc (0:ℝ) ρ) (hy : bracket y ≤ z₀^(-θ))
    (hw : (2*z₀^(-θ))^n * z₀^F ≤ ε/(z₀^(-μ))^m)
    (hh : sample (CapMass.cap r) f y ≤ z₀^F*r^κ) :
    (1+‖y‖)^n * sample (CapMass.cap r) f y ≤ ε/(ρ^(-μ))^m*r^κ := by
  have hz' := hz.1
  have hρ := hz.1.trans_le hz.2
  have h₁ : 1+‖y‖ ≤ 2*z₀^(-θ) := by linarith [norm_le_bracket y,bracket_ge_one y]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n) hh
    (CapMass.cap_nonneg hf _ _) (by positivity)).trans ?_
  rw [← mul_assoc]
  have h₂ := Real.rpow_le_rpow_of_nonpos hz.1 hz.2 (neg_nonpos.mpr hμ.le)
  exact mul_le_mul_of_nonneg_right (hw.trans (div_le_div_of_nonneg_left hε.le
    (by positivity) (Real.rpow_le_rpow (by positivity) h₂ hm.le))) (by positivity)

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
