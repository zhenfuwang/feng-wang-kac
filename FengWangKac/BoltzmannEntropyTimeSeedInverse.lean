import FengWangKac.BoltzmannEntropyCompactSeed
import FengWangKac.BoltzmannHSUaqAction
import FengWangKac.BoltzmannLongIntegrated

/-! # A uniform inverse-square estimate from an upper density bound -/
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

def price (M : ℝ) := 1 + M * ∫ x, localPower (-2) x

theorem price_pos (hM : 0 < M) : 0 < price M :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hM.le (integral_nonneg (localPower_nonneg _)))

theorem inverse_cap (hf : Density f) (hu : ∀ v, f v ≤ M) (hM : 0 < M) :
    InverseBound f (price M) := by
  intro w
  have hg : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have h₁ : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have h₂ : Expected volume (fun v => localPower (-2) (v-w)) (∫ x, localPower (-2) x) :=
    ⟨hg.localPower_integrable.comp_sub_right w,(integral_sub_right_eq_self _ _).le⟩
  refine (h₁.add (h₂.scale hM.le)).mono
    ((inverse_meas.comp (measurable_id.sub measurable_const)).mul hf.measurable)
    (fun v => mul_nonneg (inverse_nn _) (hf.nonneg v)) (fun v => ?_)
  by_cases h : ‖v-w‖ < 1
  · refine le_add_of_nonneg_of_le (hf.nonneg _) ?_
    rw [localPower,indicator_of_mem (show ‖v-w‖ ∈ Iio (1:ℝ) from h),Real.rpow_neg
      (norm_nonneg _),Real.rpow_two,inverse,mul_comm]
    exact mul_le_mul_of_nonneg_right (hu v) (by positivity)
  refine le_add_of_le_of_nonneg (mul_le_of_le_one_left (hf.nonneg _) ?_)
    (mul_nonneg hM.le (localPower_nonneg _ _))
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (not_lt.mp h))

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
