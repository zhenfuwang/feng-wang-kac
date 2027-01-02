import FengWangKac.BoltzmannEntropyTimeSeedFlow

/-! # Weak time continuity from a common peak bound -/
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

theorem change (hu : LogSolution b γ u T c C a A L) (hb : FirstMoment b) (hγ : VerySoft γ)
    (hM : 0 < M) (hu' : ∀ s ∈ Icc 0 T, ∀ v, u s v ≤ M)
    (hp : Comparison.Probe ψ K) (hB : ∀ v, ‖ψ v‖ ≤ B) (ht : t ∈ Icc 0 T) :
    |(∫ v, ψ v * u t v) - ∫ v, ψ v * u 0 v| ≤
      K*((1+price M)*ClassicalUpgrade.moment b)*t := by
  rw [((quadratic hp hB).equation hu hb.folded hγ ht).2,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K*((1+price M)*ClassicalUpgrade.moment b)) ?_).trans_eq
    (by rw [sub_zero,abs_of_nonneg ht.1])
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  have h : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.trans ht.2⟩
  rw [flow_identity (hu.slice s h) hb hγ hp hB]
  have hd := SharpCooling.density (hu.slice s h)
  exact hp.bound_flow hd hγ (inverse_cap hd (hu' s h) hM) (price_pos hM).le hb

theorem monotone (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc 0 T) : boltzmannEntropy (u t) ≤ boltzmannEntropy (u 0) := by
  have h := (LongTime.entropy_balance hu hb hγ ht).2
  rw [intervalIntegral.integral_of_le ht.1] at h
  refine le_trans (le_add_of_nonneg_right ?_) h.le
  exact setIntegral_nonneg measurableSet_Ioc (fun r hr =>
    LongTime.rate_nonneg (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩).density b γ)

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
