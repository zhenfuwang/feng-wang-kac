import FengWangKac.BoltzmannAdaptiveGlobal
import FengWangKac.BoltzmannAdaptiveMean

/-! # The sharp unweighted time average at the critical density scale -/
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

theorem bounded_iff (hl : S.Limit φ u) (ht : 0 < T) (hv : 0 < ν₀) :
    BoundedMean u κ ν₀ T ↔ Condition u κ ν₀ T :=
  ⟨fun h => h.averages hl ht hv,fun ⟨_,_,h⟩ => h.bounded⟩

/-- One arbitrary finite bound suffices. No estimate on a smaller time
interval, no smallness and no velocity weight is required. -/
theorem mean_criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    BoundedMean u (-γ-ν₀) ν₀ T ↔ LocallyBounded u T :=
  (bounded_iff hl ht hb.exponent.1).trans (criterion hl hb hc ht)

/-- At a regular time the normalized excess eventually vanishes.
At a singular time it exceeds every fixed threshold along a sequence. -/
theorem dichotomy (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    (∀ᶠ r in 𝓝[>] (0:ℝ), mean u (-γ-ν₀) ν₀ T r = 0) ∨
    (∀ Z : ℝ, ∃ᶠ r in 𝓝[>] (0:ℝ), Z < mean u (-γ-ν₀) ν₀ T r) := by
  by_cases h : LocallyBounded u T
  · left
    have hv := hb.exponent.1
    filter_upwards [quiet hl ht hv (show -γ-ν₀ < 3 by linarith [S.soft.1]) h] with r hr
    unfold mean
    rw [div_eq_mul_inv]
    exact mul_eq_zero_of_left (setIntegral_eq_zero_of_forall_eq_zero
      (fun _ hz => hr _ (Ioc_subset_Icc_self hz))) _
  right
  intro Z
  by_contra hh
  rw [not_frequently] at hh
  exact h ((mean_criterion hl hb hc ht).mp ⟨Z,hh.mono (fun _ hr => le_of_not_gt hr)⟩)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
