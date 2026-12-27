import FengWangKac.BoltzmannPhaseScaling
import FengWangKac.BoltzmannMomentForm

/-! # A characteristic function central limit theorem for velocity laws with finite energy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

def scaledFrequency (n : ℕ) (ξ : Velocity) := (√(n:ℝ))⁻¹ • ξ

theorem scaledPhase_measurable (n : ℕ) (ξ : Velocity) :
    Measurable (fun v => scaledPhase n ⟪v,ξ⟫_ℝ) := by
  unfold scaledPhase phaseRemainder phase
  fun_prop

variable [IsProbabilityMeasure μ]

theorem HasEnergy.first (h : HasEnergy μ) : Integrable (fun v => v) μ := by
  refine ((integrable_const (μ := μ) (1:ℝ)).add h.integrable).mono' (by fun_prop)
    (ae_of_all _ fun v => ?_)
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (‖v‖-1/2)]

theorem HasEnergy.scaled_integral (h : HasEnergy μ) (hc : (∫ v, v ∂μ) = 0)
    (ξ : Velocity) (n : ℕ) :
    (∫ v, scaledPhase n ⟪v,ξ⟫_ℝ ∂μ) = (n:ℂ) * (fourier μ (scaledFrequency n ξ) - 1) := by
  let η := scaledFrequency n ξ
  have hi : Integrable (fun v => (↑⟪v,η⟫_ℝ : ℂ)*Complex.I) μ :=
    ((h.first.inner_const (𝕜 := ℝ) η).ofReal (𝕜 := ℂ)).mul_const Complex.I
  have hz : (∫ v, ⟪v,η⟫_ℝ ∂μ) = 0 := by
    simp_rw [real_inner_comm η _]
    rw [integral_inner h.first,hc,inner_zero_right]
  have he (v : Velocity) : ⟪v,ξ⟫_ℝ / √(n:ℝ) = ⟪v,η⟫_ℝ := by
    unfold η
    rw [scaledFrequency,real_inner_smul_right,div_eq_inv_mul]
  simp only [scaledPhase,phaseRemainder,he]
  have hj := (integrable_wave (μ := μ) η).sub' (integrable_const (1:ℂ))
  change (∫ v, (n:ℂ) * (wave η v - 1 + (↑⟪v,η⟫_ℝ : ℂ)*Complex.I) ∂μ) = _
  rw [integral_const_mul,integral_add hj hi,integral_sub (integrable_wave _) (integrable_const _),
    integral_mul_const,integral_complex_ofReal,hz]
  simp [fourier,wave,η]

theorem HasEnergy.fourier_clt (h : HasEnergy μ) (hc : (∫ v, v ∂μ) = 0) (ξ : Velocity) :
    Tendsto (fun n : ℕ => fourier μ (scaledFrequency n ξ)^n) atTop
      (𝓝 (↑(exp (-(secondForm μ ξ)/2)) : ℂ)) := by
  have hl : Tendsto (fun n : ℕ => ∫ v, scaledPhase n ⟪v,ξ⟫_ℝ ∂μ) atTop
      (𝓝 (∫ v, (-(↑(⟪v,ξ⟫_ℝ^2):ℂ)/2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (scaledPhase_measurable n ξ).aestronglyMeasurable)
      ((h.inner_squared ξ).const_mul 5)
      (fun n => ae_of_all _ fun v => scaledPhase_bound n ⟪v,ξ⟫_ℝ) (ae_of_all _ fun v => scaledPhase_limit _)
  simp only [h.scaled_integral hc ξ,integral_div,integral_neg,integral_complex_ofReal] at hl
  have he := Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => fourier μ (scaledFrequency n ξ) - 1) hl
  simpa [secondForm,Complex.ofReal_exp] using he

end FengWangKac.Boltzmann
