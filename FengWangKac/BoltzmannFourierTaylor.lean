import FengWangKac.BoltzmannLaplacePowers
import FengWangKac.BoltzmannPhaseTaylor

/-! # Fourier expansion with a quantitative remainder for centered subgaussian laws -/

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
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable [IsProbabilityMeasure μ]

theorem LaplaceBound.wave_polynomial (h : LaplaceBound μ τ) (ξ : Velocity) :
    Integrable (fun v => phasePolynomial ⟪v,ξ⟫_ℝ) μ ∧
    (∫ v, phasePolynomial ⟪v,ξ⟫_ℝ ∂μ) = ↑(1 - secondForm μ ξ / 2) := by
  have hi : Integrable (fun v => (↑⟪v,ξ⟫_ℝ : ℂ)*Complex.I) μ :=
    ((h.integrable.inner_const (𝕜 := ℝ) ξ).ofReal (𝕜 := ℂ)).mul_const Complex.I
  have hj : Integrable (fun v => (↑(⟪v,ξ⟫_ℝ^2) : ℂ)/(2:ℂ)) μ :=
    ((h.finite_energy.inner_squared ξ).ofReal (𝕜 := ℂ)).div_const (2:ℂ)
  have hk := (integrable_const (μ := μ) (1:ℂ)).sub hi
  simp only [Pi.sub_def] at hk
  refine ⟨hk.sub hj,?_⟩
  unfold phasePolynomial
  rw [integral_sub hk hj,integral_sub (integrable_const _) hi,integral_mul_const,
    integral_div,integral_complex_ofReal,integral_complex_ofReal,h.direction_zero]
  simp [secondForm]

theorem LaplaceBound.fourier_taylor (h : LaplaceBound μ τ) (ξ : Velocity) :
    ‖fourier μ ξ - ↑(1 - secondForm μ ξ / 2)‖ ≤ 4 * momentBound τ 3 * ‖ξ‖^3 := by
  obtain ⟨hi,he⟩ := h.wave_polynomial ξ
  rw [fourier,← he,← integral_sub (integrable_wave _) hi]
  have hm := (h.powers 3).scale (show 0 ≤ 4*‖ξ‖^3 by positivity)
  refine (norm_integral_le_of_norm_le hm.integrable ?_).trans (hm.le.trans_eq (by ring))
  filter_upwards with v
  refine (phase_taylor _).trans ?_
  calc
    _ ≤ 4 * (‖v‖*‖ξ‖)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 3) (by norm_num)
    _ = _ := by ring

end FengWangKac.Boltzmann
