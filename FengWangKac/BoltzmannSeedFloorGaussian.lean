import FengWangKac.BoltzmannSeedFloorCore

/-! # A common Gaussian lower bound after any positive delay, uniform in the kinetic power -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem gaussian (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hI : 0 < I) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I → moment 2 (u 0) ≤ I →
      ∀ t ∈ Icc δ T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨m,hm,h⟩ := after h₀ hb hν hI (half_pos hδ) 1
  obtain ⟨c₀,hc,A₀,ha,h'⟩ := SpatialFloor.create hb
    (show 1 ≤ capCost I from le_max_left _ _)
    (show min δ 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hδ one_pos,min_le_right _ _⟩)
    (show min m 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hm one_pos,min_le_right _ _⟩)
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu hi he t ht v
  have hsoft : VerySoft γ := ⟨h₀.1.trans_le hγ.1,hγ.2⟩
  have ht' : δ/2 ∈ Icc (0:ℝ) T := ⟨by positivity,by linarith [ht.1,ht.2]⟩
  have h₀ := shifted_log hu ht'
  have h₁ := h hγ hg hs hu hi he
  have h₂ := h' hsoft h₀ (fun r hr =>
    common_growth hb hsoft hg hs hu hi _ (Icc_subset_Icc ht'.1 le_rfl (add_time hr)))
    (fun r hr v hv => (min_le_left _ _).trans (h₁ _ (add_time hr) v hv))
    (t-δ/2) ⟨by linarith [min_le_left δ 1,ht.1],sub_le_sub ht.2 le_rfl⟩ v
  simpa [translateTime] using h₂

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
