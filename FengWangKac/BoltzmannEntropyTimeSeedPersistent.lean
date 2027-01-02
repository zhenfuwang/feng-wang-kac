import FengWangKac.BoltzmannEntropyTimeSeedContinuity

/-! # Persistence of a common ball after one bounded entropy production slice -/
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

theorem persistent (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (K : ℝ) (hJ : 0 < J) (hM : 0 < M) :
    ∃ R ≥ (1:ℝ), ∃ r ∈ Ioc (0:ℝ) 1, ∃ m ∈ Ioc (0:ℝ) 1, ∃ τ > (0:ℝ),
    ∀ ⦃u : ℝ → Velocity → ℝ⦄ ⦃γ T c C a A L : ℝ⦄,
      LogSolution b γ u T c C a A L → VerySoft γ →
      (∀ s ∈ Icc 0 T, ∀ v, u s v ≤ M) →
      (∀ s ∈ Icc 0 T, Relaxation.moment 4 (u s) ≤ J) → dissipationRate b γ (u 0) ≤ K →
      ∃ y : Velocity, ‖y‖ ≤ R ∧ ∀ t ∈ Icc 0 T, t ≤ τ →
        (∫ v, Seed.deficit (u t) y r m v) ≤ π*m/48*r^3 := by
  obtain ⟨R,hR,r,hr,m,hm,h⟩ := EntropyCompact.seed hb K hJ hM
  have hr' := hr.1
  have hm' := hm.1
  obtain ⟨τ,hτ,h'⟩ := EntropySeed.continuity hb hν J K hM (by positivity : 0 < π*m/96*r^3)
  refine ⟨R,hR,r,hr,m,hm,τ,hτ,?_⟩
  intro u γ T c C a A L hu hγ hu' hj hk
  have hz := left_mem_Icc.mpr hu.time
  obtain ⟨y,hy,hy'⟩ := h hu.initial hγ (hu' 0 hz) (hj 0 hz) hk
  refine ⟨y,hy,fun t ht ht' => (Seed.transfer (SharpCooling.density (hu.slice _ ht))
    (SharpCooling.density hu.initial) y r m).trans ?_⟩
  linarith only [hy',h' hu hγ hu' hj hk t ht ht']

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
