import FengWangKac.BoltzmannEntropyCompactCross

/-! # The cost of translating a Gaussian probe is independent of its variance -/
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

def integrand (μ μ' : Measure Velocity) (z ζ : Velocity) :=
  wave ζ z * conj (fourier μ' ζ) * fourier μ ζ

theorem integrand_int [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsFiniteMeasure ρ'] (z : Velocity) : Integrable (integrand μ μ' z) ρ' := by
  have hc : Continuous (fun ζ => wave ζ z) := by unfold wave phase; fun_prop
  have hh : Continuous (integrand μ μ' z) := (hc.mul
    (Complex.continuous_conj.comp fourier_continuous)).mul fourier_continuous
  refine Integrable.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ fun ζ => ?_)
  rw [integrand,norm_mul,norm_mul,wave_norm,one_mul,RCLike.norm_conj]
  exact mul_le_one₀ (fourier_norm _) (norm_nonneg _) (fourier_norm _)

theorem integrand_sub (μ μ' : Measure Velocity) (z ζ : Velocity) :
    ‖integrand μ μ' z ζ-integrand μ μ' 0 ζ‖ = cross μ μ' z ζ := by
  have h₀ : wave ζ 0 = 1 := by simp [wave,phase]
  rw [integrand,integrand,h₀,← sub_mul,← sub_mul,norm_mul,norm_mul,RCLike.norm_conj,cross]
  ring

theorem compare_filtered [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (ha : 0 < a)
    (hc : Expected volume (cross μ μ' z) ε) :
    |(∫ v, smear a μ (v-z) ∂μ') - ∫ v, smear a μ v ∂μ'| ≤ factor*ε := by
  let ρ := thermalLaw (inv_pos.mpr ha)
  let F := integrand μ μ'
  have hi : Integrable (F z) ρ := integrand_int _
  have hj : Integrable (F 0) ρ := integrand_int _
  have hx : Integrable (cross μ μ' z) ρ := by
    refine (hi.sub hj).norm.congr (ae_of_all _ fun ζ => ?_)
    exact integrand_sub μ μ' z ζ
  obtain ⟨hq,hq'⟩ := filter_int ha hx
  have hb := pairing (μ := μ) (μ' := μ') ha 0
  simp only [sub_zero] at hb
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,pairing ha,hb,← mul_sub,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (thermalScale_pos ha).le]
  change thermalScale a * ‖(∫ ζ, F z ζ ∂ρ)-(∫ ζ, F 0 ζ ∂ρ)‖ ≤ _
  rw [← integral_sub hi hj]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (thermalScale_pos ha).le).trans ?_
  simp_rw [show ∀ ζ, ‖F z ζ - F 0 ζ‖ = cross μ μ' z ζ from integrand_sub μ μ' z]
  rw [← hq']
  refine mul_le_mul_of_nonneg_left ((integral_mono hq hc.integrable
    (fun ζ => ?_)).trans hc.le) factor_pos.le
  exact mul_le_of_le_one_right (cross_nn _ _ _ _)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
