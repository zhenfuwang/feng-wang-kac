import FengWangKac.BoltzmannSeedFloorChoice
import FengWangKac.BoltzmannSmearInversion
import FengWangKac.BoltzmannBobylev
import FengWangKac.BoltzmannWaveTests

/-! # A Gaussian pairing identity for probability laws -/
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

theorem wave_conj (ζ v : Velocity) : wave ζ (-v) = conj (wave ζ v) := by
  rw [wave,wave,phase,phase,inner_neg_left,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf

theorem pairing [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (ha : 0 < a)
    (z : Velocity) :
    (↑(∫ v, smear a μ (v-z) ∂μ') : ℂ) = (thermalScale a : ℂ) *
      ∫ ζ, wave ζ z * conj (fourier μ' ζ) * fourier μ ζ ∂thermalLaw (inv_pos.mpr ha) := by
  let G := fun (v ζ : Velocity) => wave ζ (-(v-z)) * fourier μ ζ
  have hi : Integrable (Function.uncurry G) (μ'.prod (thermalLaw (inv_pos.mpr ha))) := by
    have hc : Continuous (Function.uncurry G) := by
      have := fourier_continuous (μ := μ)
      unfold Function.uncurry G wave phase
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun v => ?_)
    dsimp only [Function.uncurry,G]
    rw [norm_mul,wave_norm,one_mul]
    exact fourier_norm _
  rw [← integral_complex_ofReal]
  simp_rw [smear_inversion ha,inverseWave]
  rw [integral_const_mul,integral_integral_swap hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only [G]
  simp_rw [neg_sub,sub_eq_add_neg,wave_add,wave_conj]
  rw [integral_mul_const,integral_const_mul,integral_conj]
  rfl

theorem diagonal [IsProbabilityMeasure μ] (ha : 0 < a) :
    (∫ v, smear a μ v ∂μ) = thermalScale a *
      ∫ ζ, ‖fourier μ ζ‖^2 ∂thermalLaw (inv_pos.mpr ha) := by
  apply Complex.ofReal_injective
  have h := pairing (μ := μ) (μ' := μ) ha 0
  have h₀ (ζ : Velocity) : wave ζ 0 = 1 := by simp [wave,phase]
  simp only [sub_zero,h₀,one_mul,Complex.conj_mul'] at h
  simp only [Complex.ofReal_mul,← integral_complex_ofReal,Complex.ofReal_pow] at *
  exact h

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
