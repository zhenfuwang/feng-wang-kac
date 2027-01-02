import FengWangKac.BoltzmannEntropyTimeSeedCore
import FengWangKac.BoltzmannSpatialFloorCreation

/-! # Gaussian lower bounds without initial Fisher, derivative or positivity constants -/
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
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

/-- Peak and fourth moment control suffice on the observation interval.
The constants are common to all very soft powers, with no sphere gap assumption. -/
theorem gaussian (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hJ : 0 < J) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ c₀ > (0:ℝ), ∃ A₀ > (0:ℝ), ∀ ⦃γ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      LogSolution b γ u T c C a A L → VerySoft γ →
      (∀ t ∈ Icc 0 T, ∀ v, u t v ≤ M) →
      (∀ t ∈ Icc 0 T, Relaxation.moment 4 (u t) ≤ J) →
      ∀ t ∈ Icc δ T, ∀ v, bell c₀ A₀ v ≤ u t v := by
  obtain ⟨m,hm,h⟩ := EntropySeed.after hb hν hJ hM (half_pos hδ)
  obtain ⟨c₀,hc,A₀,ha,h'⟩ := SpatialFloor.create hb (growth_one M)
    (show min δ 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hδ one_pos,min_le_right _ _⟩)
    (show min m 1 ∈ Ioc (0:ℝ) 1 from ⟨lt_min hm one_pos,min_le_right _ _⟩)
  refine ⟨c₀,hc,A₀,ha,?_⟩
  intro γ T c C a A L u hu hγ hu' hj t ht v
  have hU : Control u T M J := ⟨hu',hj⟩
  have hd : δ/2 ∈ Icc (0:ℝ) T := ⟨by positivity,by linarith [ht.1,ht.2]⟩
  have hs := shifted_log hu hd
  have h₁ := h hu hγ hU
  have h₂ := h' hγ hs ((hU.shift hd).growth hs)
    (fun r hr v hv => (min_le_left _ _).trans
      (h₁ _ (add_time hr) v (hv.trans (by norm_num))))
    (t-δ/2) ⟨by linarith [min_le_left δ 1,ht.1],sub_le_sub ht.2 le_rfl⟩ v
  simpa [translateTime] using h₂

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
