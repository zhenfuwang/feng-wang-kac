import FengWangKac.BoltzmannRibbonPatchPressure
import FengWangKac.BoltzmannRibbonPatchMass
import FengWangKac.BoltzmannAngularWindowRegular

/-! # Local regularity from the two-scale excess condition -/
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

open Partial Relaxation

theorem Thin.regular (hw : Thin u s T (-γ-ν₀)) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ+ν₀ < -2)
    (hs : 0 ≤ s) (ht : s < T) : LocallyBounded u T := by
  have hk : 2 ≤ -γ-ν₀ := by linarith
  have ht' := hs.trans_lt ht
  obtain ⟨K,hK,hm⟩ := hw.mass hl hs ht (by linarith)
  obtain ⟨τ,hτ,ht₀⟩ := exists_between ht
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), Icc (T-1*r^ν₀) T ⊆ Icc τ T := by
    filter_upwards [small_cost hb.exponent.1 (sub_pos.mpr ht₀) 1] with r hr
    exact Icc_subset_Icc_left (by linarith)
  have h₂ : FreeCone.Caps u T 1 ν₀ (-γ-ν₀) K := by
    filter_upwards [h₁,self_mem_nhdsWithin] with r hr hr'
    intro t htt
    exact CapMass.peak_le fun x => (hm t (Icc_subset_Icc_left hτ.le (hr htt))).cap
      (mem_Ioi.mp hr') x
  refine AngularWindow.regular hl hb hc ht' one_pos h₂ ?_
  intro Y hY ε hε
  obtain ⟨a,ha,h⟩ := vanishing hl hb hk (by ring) hs hτ hK hm hw hY.le hε
  filter_upwards [h₁,Ioc_mem_nhdsGT ha] with r hr hr'
  intro t htt y hy
  exact h t (hr htt) r hr' y ((norm_le_bracket y).trans hy)

end RibbonPatch
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
