import FengWangKac.BoltzmannEntropyCompactMultiplier

/-! # Uniform translation control of the gain-density Fourier product -/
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

theorem cross_cont [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (z : Velocity) :
    Continuous (cross μ μ' z) := by
  have hc : Continuous (fun ζ => wave ζ z) := by unfold wave phase; fun_prop
  exact ((hc.sub continuous_const).norm.mul fourier_continuous.norm).mul fourier_continuous.norm

theorem cross_nn (μ μ' : Measure Velocity) (z ζ : Velocity) : 0 ≤ cross μ μ' z ζ := by
  unfold cross
  positivity

theorem cross_estimate (hb : b.Cutoff) (hfold : b.Folded) (I J : ℝ) (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ (μ : Measure Velocity) [IsProbabilityMeasure μ],
      Expected μ (fun v => ‖v‖) I → Expected volume (energy μ) J →
      ∀ z : Velocity, ‖z‖ ≤ r → Expected volume (cross μ (gainLaw b μ μ) z) ε := by
  obtain ⟨δ,hd,he⟩ := choose_length (8*J+J) hε
  obtain ⟨R,hR,h⟩ := small hb I J (pow_pos hd 2)
  refine ⟨δ/R,by positivity,fun μ _ hi hj z hz => ?_⟩
  haveI := gainLaw_prob (μ := μ) (ν := μ) hb
  have ha := large_estimate hb hfold energy_cont.measurable (energy_nn _) hj
  refine (((ha.add hj).scale hd.le).trans ((mul_comm _ _).le.trans he)).mono
    (cross_cont _).measurable (cross_nn _ _ _) (fun ζ => ?_)
  exact comparison hb hd (multiplier hb hR hd hz (fun hζ => h μ hi hj ζ hζ _))

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
