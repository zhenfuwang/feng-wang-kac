import FengWangKac.BoltzmannAdaptiveConfig

/-! # Polynomial pressure thresholds for the two drift estimates -/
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

theorem threshold_bound (hη : 6*ℓ+m < η) (hη' : 2+m < η) (hη₀ : 0 < η)
    (γ G H K B τ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      threshold γ G H K B (ε^(-ℓ)) (ε^m) ε (τ*ε) ≤ ε^(-η) := by
  have h := ((Power.const (CapMass.nearCost γ G)).mul ((Power.base (-ℓ)).pow 6)).mul
    (Power.const ((2*H*K)^2))
  have h₁ := ((Power.const (32*B)).mul (h.div (Power.base m))).small
    (δ := -η) (by push_cast; linarith)
  have h₂ := ((Power.const (32*B)).mul (((Power.base m).mul
    (Power.const K)).div (Power.base m))).small (δ := -η) (by linarith)
  have h₃ := ((Power.const (32*B)).mul ((((Power.const (4*K)).div
    ((Power.const τ).mul Power.linear)).mul ((Power.const K).div Power.linear)).div
    (Power.base m))).small (δ := -η) (by linarith)
  simpa only [threshold,nearCharge,mul_add] using ((h₁.add h₂).add h₃).unit

theorem polynomial (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hB : 1 ≤ B) (hK : 1 ≤ K) (hg : 1 ≤ G) (hC : 1 ≤ C) (γ κ P H τ : ℝ) :
    ∃ η > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ N ≥ ε^(-η),
      ∃ Q, Config γ ν₀ κ l D G C H K B P ε (τ*ε) N Q := by
  have hv := hb.exponent.1
  obtain ⟨j,a,ℓ,q,m,h⟩ := powers hv P
  have hm : 0 < m := by linarith [h.delay,mul_pos h.ratio hv]
  have hl : 0 < ℓ := by linarith [h.split,h.ratio,h.large]
  have hq := hl.trans h.width
  let η := 10+7*ℓ+2*m+q
  have hη : 0 < η := by unfold η; positivity
  have h₀ := (Power.const 4096).small (δ := -η) (by linarith)
  have h₁ := (Power.base (-q)).small (δ := -η) (by unfold η; linarith)
  have h₂ := (Power.const (32*B)).small (δ := -η) (by linarith)
  have h₃ := ((Power.const (32*B)).mul ((Power.const (factor κ K 1)).mul
    (Power.base (-ℓ)))).small (δ := -η) (by unfold η; linarith)
  let F := 32*B*factor κ K (saving ν₀/4)
  have h₄ := (((Power.const F).mul ((Power.const K).div Power.linear)).pow 2).small
    (δ := -η) (by push_cast; unfold η; linarith)
  have h₅ := threshold_bound (show 6*ℓ+m < η by unfold η; linarith)
    (by unfold η; linarith) hη γ G H K B τ
  refine ⟨η,hη,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,CriticalBand.aperture hb.lower_pos h.thin h.ratio ν₀ G 1 D,
    h.scales hv G (C*K) K,h₀.unit,h₁.unit,h₂.unit,h₃.unit,h₄.unit,h₅]
    with ε hε hc hs h₀' h₁' h₂' h₃' h₄' h₅' N hN
  refine configure ⟨hv,hν⟩ hB hK hg hC hε.1 hc hs (h₀'.trans hN) (h₁'.trans hN)
    (h₂'.trans hN) (h₃'.trans hN) (le_trans ?_ (h₄'.trans hN)) (h₅'.trans hN)
  have h₆ : 1 ≤ K/ε := (one_le_div hε.1).mpr (hε.2.trans hK)
  have h₇ := Real.rpow_le_rpow_of_exponent_le h₆
    (show saving ν₀/4 ≤ 1 by unfold saving; linarith)
  rw [Real.rpow_one] at h₇
  rw [mul_pow, mul_pow F]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.rpow_nonneg (zero_le_one.trans h₆) _) h₇ 2) (sq_nonneg F)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
