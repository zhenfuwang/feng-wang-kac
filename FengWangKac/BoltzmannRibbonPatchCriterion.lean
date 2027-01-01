import FengWangKac.BoltzmannRibbonPatchRegional
import FengWangKac.BoltzmannRibbonPatchRegular
import FengWangKac.BoltzmannCriticalBandEndpoint

/-! # A two-scale excess characterization of regularity -/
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
namespace RibbonPatch
open LocalMass.Interior CriticalBand Packets Sharp.Rosenthal
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

def Test (u : ℝ → Velocity → ℝ) (T κ : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, Thin u s T κ

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) :
    Test u T (-γ-ν₀) ↔ Partial.LocallyBounded u T := by
  constructor
  · rintro ⟨s,hs,hw⟩
    exact hw.regular hl hb hc hs.1 hs.2
  intro hh
  have h₁ := (CriticalBand.criterion hl hb hc ht).mpr hh
  obtain ⟨s,hs,X,hX⟩ := h₁.closed hl (by linarith [exponent_gt S.soft hb.exponent.1 hc])
  refine ⟨s,hs,thin_of_regional (α := 0) (P := CriticalBand.exponent γ ν₀) (X := X) hl hs.1
    (by rw [zero_add,CriticalBand.balance S.soft hb.exponent.1]) (by norm_num) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  exact regional_zero (hl.density _ (hs.1.trans ht'.1.le)) (hX t (Ioc_subset_Icc_self ht'))

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
