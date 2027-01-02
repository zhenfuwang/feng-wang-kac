import FengWangKac.BoltzmannAngularPressureCriterion

/-! # A necessary angular concentration at singular times with critical ball growth -/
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
namespace AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}

theorem singular (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : s ∈ Ico (0:ℝ) T)
    (hK : 1 ≤ K) (hm : ∀ t ∈ Icc s T, Mass (u t) (-γ-ν₀) K)
    (hT : ¬ Partial.LocallyBounded u T) :
    ∃ δ > (0:ℝ), ∀ a > (0:ℝ), ∃ θ ∈ Ioc (0:ℝ) a, ∀ B ≥ (0:ℝ), ∃ R > (0:ℝ),
      ∃ᶠ t in ae (volume.restrict (Ioc s T)), ∃ x e,
        B < (∫ w, outer (u t) x (-γ-ν₀) R w) ∧
        δ*θ^(-γ-ν₀-2)*(∫ w, outer (u t) x (-γ-ν₀) R w) <
          ∫ w in cone x e θ, outer (u t) x (-γ-ν₀) R w := by
  have hw : ¬ Cones u s T (-γ-ν₀) := fun h =>
    hT ((criterion hl hb hc (hs.1.trans_lt hs.2)).mp ⟨s,hs,K,hK,hm,h⟩)
  unfold Cones at hw
  push Not at hw
  obtain ⟨δ,hδ,ha⟩ := hw
  refine ⟨δ,hδ,fun a ha' => ?_⟩
  obtain ⟨θ,hθ,h₁⟩ := ha a ha'
  refine ⟨θ,hθ,fun B hB => ?_⟩
  obtain ⟨R,hR,h₂⟩ := h₁ B hB
  refine ⟨R,hR,?_⟩
  rw [Filter.Frequently]
  intro hn
  apply h₂
  filter_upwards [hn,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro x e
  by_contra! hh
  have hf := (hm t (Ioc_subset_Icc_self ht')).density
  have hn₀ := outer_nonneg hf x (-γ-ν₀) R
  have hi := outer_integrable hf (by linarith : 0 < -γ-ν₀) hR x
  have hθ₀ := hθ.1
  have h₃ := setIntegral_le_integral (s := cone x e θ) hi (ae_of_all _ hn₀)
  exact ht ⟨x,e,lt_of_le_of_lt (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (integral_nonneg hn₀))) (hh.trans_le h₃),
    lt_of_le_of_lt (le_add_of_nonneg_right hB) hh⟩

end AngularPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
