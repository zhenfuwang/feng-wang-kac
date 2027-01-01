import FengWangKac.BoltzmannAdaptiveExcess

/-! # One normalized excess integral per radius -/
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

/-- A single terminal window and a single density level for each radius. -/
def mean (u : ℝ → Velocity → ℝ) (κ ν₀ T r : ℝ) :=
  (∫ z in Ioc (T-r^ν₀) T, Superlevel.tail (r^(κ-3)) (u z)) / r^(κ+ν₀)

def BoundedMean (u : ℝ → Velocity → ℝ) (κ ν₀ T : ℝ) : Prop :=
  ∃ X : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), mean u κ ν₀ T r ≤ X

theorem Averages.bounded (h : Averages u κ ν₀ T X r₀) : BoundedMean u κ ν₀ T := by
  refine ⟨X,?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.radius] with r hr
  have hr' := hr.1
  unfold mean
  rw [div_le_iff₀ (by positivity),Real.rpow_add hr',mul_comm (r^κ),← mul_assoc]
  exact h.total r hr _ _ le_rfl (sub_le_self _ (by positivity)) le_rfl

theorem BoundedMean.averages (h : BoundedMean u κ ν₀ T) (hl : S.Limit φ u)
    (hT : 0 < T) (hν : 0 < ν₀) : ∃ X r₀, Averages u κ ν₀ T X r₀ := by
  obtain ⟨X,hX⟩ := h
  have hw := (shrink hν).eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT hT))
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hX.and hw)
  refine ⟨max 1 X,a,ha,lt_max_of_lt_left one_pos,?_⟩
  intro r hr s t hs _ ht
  have hr' := hr.1
  obtain ⟨h₁,h₂⟩ := hh hr
  have h₃ : 0 ≤ T-r^ν₀ := sub_nonneg.mpr h₂.2
  have h₄ := excess_int hl h₃ (show 0 < r^(κ-3) by positivity) T
  refine (setIntegral_mono_set h₄ (ae_of_all _ (fun _ => Superlevel.tail_nn _ _))
    (Ioc_subset_Ioc hs ht).eventuallyLE).trans ?_
  have h₅ : mean u κ ν₀ T r ≤ max 1 X := h₁.trans (le_max_right _ _)
  unfold mean at h₅
  rwa [div_le_iff₀ (by positivity),Real.rpow_add hr',mul_comm (r^κ),← mul_assoc] at h₅

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
