import FengWangKac.BoltzmannEntropyCompactAverage

/-! # Uniform angular decay of the smaller Fourier factor -/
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
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem choose_length (K : ℝ) (hε : 0 < ε) :
    ∃ r > (0:ℝ), K*r ≤ ε := by
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc (0:ℝ) 1 from
    Ioc_mem_nhdsGT one_pos).and (small_cost one_pos hε K)).exists
  rw [Real.rpow_one] at h
  exact ⟨r,hr.1,h⟩

theorem small (hb : b.Cutoff) (I J : ℝ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ (μ : Measure Velocity) [IsProbabilityMeasure μ],
      Expected μ (fun v => ‖v‖) I → Expected volume (energy μ) J →
      ∀ ζ : Velocity, R ≤ ‖ζ‖ → ∀ e : Direction,
        (∫ σ, energy μ (splitFreq ζ σ).2 ∂angleLaw b e) ≤ ε := by
  obtain ⟨r,hr,h₁⟩ := choose_length (4*I) (half_pos hε)
  obtain ⟨δ,hδ,h₂⟩ := choose_length ((vol r)⁻¹*J) (half_pos hε)
  obtain ⟨R,hR,h₃⟩ := hits_small hb hδ hr
  refine ⟨R,hR,fun μ _ hi hj ζ hζ e => (small_average hb hi hj hδ hr (h₃ ζ hζ e)).trans ?_⟩
  linarith only [h₁,h₂]

theorem small_density (hb : b.Cutoff) (I M : ℝ) (hε : 0 < ε) :
    ∃ R > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃c C a A L : ℝ⦄, LogSlice f c C a A L →
      (∀ v, f v ≤ M) → moment 2 f ≤ I → ∀ ζ : Velocity, R ≤ ‖ζ‖ → ∀ e : Direction,
        (∫ σ, energy (velocityLaw f) (splitFreq ζ σ).2 ∂angleLaw b e) ≤ ε := by
  obtain ⟨R,hR,h⟩ := small hb I (M/factor) hε
  refine ⟨R,hR,?_⟩
  intro f c C a A L hf hu he
  haveI := velocityLaw_prob hf.density
  exact h _ (moment_bound hf he) (square_integral hf.density hu)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
