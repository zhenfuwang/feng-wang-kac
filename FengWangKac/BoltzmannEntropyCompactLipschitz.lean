import FengWangKac.BoltzmannEntropyCompactEnergy

/-! # A frequency modulus fixed by the second moment -/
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

theorem moment_bound (hf : LogSlice f c C a A L) (he : moment 2 f ≤ I) :
    Expected (velocityLaw f) (fun v => ‖v‖) I := by
  have h : Expected (velocityLaw f) (fun v => bracket v^2) I := by
    refine ⟨(velocityLaw_integrable hf.density).mpr (weight_int hf (by decide : 0 < 2)),?_⟩
    rw [velocityLaw_integral hf.density]
    exact he
  refine h.mono (by fun_prop) (fun _ => norm_nonneg _) (fun v => ?_)
  rw [bracket_sq]
  nlinarith [sq_nonneg (‖v‖-1)]

theorem modulus [IsProbabilityMeasure μ] (he : Expected μ (fun v => ‖v‖) I)
    (ζ ξ' : Velocity) : ‖fourier μ ζ-fourier μ ξ'‖ ≤ 2*I*‖ζ-ξ'‖ := by
  rw [fourier,fourier,← integral_sub (integrable_wave _) (integrable_wave _)]
  have ha := he.scale (by positivity : 0 ≤ 2*‖ζ-ξ'‖)
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono ((integrable_wave ζ).sub (integrable_wave ξ')).norm ha.integrable
    (fun v => ?_)).trans (ha.le.trans_eq (by ring))
  change ‖wave ζ v-wave ξ' v‖ ≤ 2*‖ζ-ξ'‖*‖v‖
  have h (x : Velocity) : wave x v = wave v x := by rw [wave,wave,real_inner_comm]
  rw [h,h]
  exact (wave_difference _ _ _).trans_eq (by ring)

theorem energy_modulus [IsProbabilityMeasure μ] (he : Expected μ (fun v => ‖v‖) I)
    (ζ ξ' : Velocity) : energy μ ζ ≤ energy μ ξ'+4*I*‖ζ-ξ'‖ := by
  have h := (norm_sub_norm_le (fourier μ ζ) (fourier μ ξ')).trans (modulus he ζ ξ')
  have hi : 0 ≤ I := (integral_nonneg (fun _ => norm_nonneg _)).trans he.le
  unfold energy
  nlinarith only [mul_le_mul h (add_le_add (fourier_norm (μ := μ) ζ) (fourier_norm (μ := μ) ξ'))
    (by positivity) (by positivity)]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
