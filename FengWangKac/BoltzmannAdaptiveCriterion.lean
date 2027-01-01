import FengWangKac.BoltzmannAdaptiveQuiet

/-! # An exact terminal time-average criterion for strict supercriticality -/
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

theorem Condition.test (h : Condition u κ ν₀ T) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hT : 0 < T) (hj : 0 < j) (hε : 0 < ε) :
    WindowMass.InteriorTest u T κ ν₀ j ε (1/8) := by
  obtain ⟨X,r₀,hw⟩ := h
  obtain ⟨τ,hτ,hT'⟩ := exists_between hT
  obtain ⟨a,ha,hh⟩ := all_balls hl hb hk he hT le_rfl hτ hw hj hε
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha,small_cost hb.exponent.1 (sub_pos.mpr hT')
    (1/8)] with r hr hd
  intro t ht x _
  exact hh t ⟨by linarith only [ht.1,hd],ht.2.le⟩ r hr (by linarith only [ht.1]) x

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Condition u (-γ-ν₀) ν₀ T ↔ LocallyBounded u T := by
  have hv := hb.exponent.1
  obtain ⟨δ,hδ,h⟩ := WindowMass.criterion hl hb hc (by norm_num : (0:ℝ) < 1/8)
  exact ⟨fun hh => (h T ht).mp (hh.test hl hb (by linarith) (by ring) ht (by positivity) hδ),
    of_regular hl ht hv (by linarith [S.soft.1])⟩

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
