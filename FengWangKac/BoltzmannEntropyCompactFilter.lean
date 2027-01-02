import FengWangKac.BoltzmannEntropyCompactPairing
import FengWangKac.BoltzmannHSLrFatou

/-! # Control of Fourier energy through the Gaussian filter -/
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

def factor := (thermalScale 1)^2

theorem factor_pos : 0 < factor := pow_pos (thermalScale_pos one_pos) _

def filterWeight (a : ℝ) (ζ : Velocity) := exp (-(a/2)*‖ζ‖^2)

theorem convert_weight (ha : 0 < a) (ζ : Velocity) :
    thermalScale a * thermal a⁻¹ 0 ζ = factor * filterWeight a ζ := by
  have he : thermalScale a * thermalScale a⁻¹ = factor := by
    unfold factor thermalScale
    rw [← mul_inv,← Real.mul_rpow (by positivity) (by positivity),sq,← mul_inv,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2
    field_simp
  rw [thermal,sub_zero,bell,← mul_assoc,he,show 1/(2*a⁻¹)=a/2 by field_simp]
  rfl

theorem filter_int (ha : 0 < a) (hi : Integrable ψ (thermalLaw (inv_pos.mpr ha))) :
    Integrable (fun ζ => ψ ζ * filterWeight a ζ) ∧
    factor * (∫ ζ, ψ ζ * filterWeight a ζ) =
      thermalScale a * (∫ ζ, ψ ζ ∂thermalLaw (inv_pos.mpr ha)) := by
  have he : (fun ζ => factor * (ψ ζ * filterWeight a ζ)) =
      fun ζ => thermalScale a * (ψ ζ * thermal a⁻¹ 0 ζ) := funext fun ζ => by
    rw [mul_left_comm,← convert_weight ha,mul_left_comm]
  constructor
  · have h := ((velocityLaw_integrable (thermal_density (inv_pos.mpr ha) 0)).mp hi).const_mul
      (thermalScale a)
    rw [← he] at h
    simpa only [← mul_assoc,inv_mul_cancel₀ factor_pos.ne',one_mul] using h.const_mul factor⁻¹
  rw [(thermal_density (inv_pos.mpr ha) 0).integral_law,← integral_const_mul,he,integral_const_mul]

theorem blur_cap (hf : PositiveDensity f) (hu : ∀ v, f v ≤ M) (ha : 0 < a) (v : Velocity) :
    blur a f v ≤ M := by
  obtain ⟨hi,he⟩ := blur_translate hf ha v
  rw [he]
  exact (integral_mono hi (integrable_const M) (fun _ => hu _)).trans_eq (by simp)

def energy (μ : Measure Velocity) (ζ : Velocity) := ‖fourier μ ζ‖^2

theorem energy_cont [IsFiniteMeasure μ] : Continuous (energy μ) :=
  fourier_continuous.norm.pow 2

theorem energy_one [IsProbabilityMeasure μ] (ζ : Velocity) : energy μ ζ ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (fourier_norm _)

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
