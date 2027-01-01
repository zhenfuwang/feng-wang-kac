import FengWangKac.BoltzmannAdaptiveInterior
import FengWangKac.BoltzmannAdaptiveControl

/-! # Uniform vanishing on bounded velocity sets inside the terminal cone -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem vanishing (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hT : 0 < T) (hs : 0 ≤ s) (hτ : s < τ)
    (hw : Averages u κ ν₀ T X r₀) (hY : 0 ≤ Y) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, T-t ≤ r^ν₀/8 → ∀ y, ‖y‖ ≤ Y →
      sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  have hv := hb.exponent.1
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ ≤ 3 := by linarith [S.soft.1]
  obtain ⟨M,hM,hm⟩ := hw.cone hl hb hν hu he hT
  obtain ⟨η,hη,hc⟩ := hw.control hl hb hk he hT
  obtain ⟨ρ,⟨hp,hr⟩,hb'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hε)).and hc).exists
  obtain ⟨a,ha,h⟩ := interior hl hb hk he hs hτ hm hM (Real.rpow_nonneg hp.le (-η)) hY hε
  refine ⟨a,ha,?_⟩
  intro t ht r hr' hrt y hy
  by_contra! hz
  have h₀ := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hr'.1.le κ)
  exact hz.not_ge (h t ht r hr' hrt y hy
    (hb' t ⟨hs.trans (hτ.le.trans ht.1),ht.2⟩ r hr'.1 hrt y (h₀.trans_lt hz)))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
