import FengWangKac.BoltzmannFourierTaylor
import FengWangKac.BoltzmannCubicEvolution

/-! # Initial Fourier comparison before and after thermal convolution -/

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

theorem gaussian_linear_error {x : ℝ} (hx : 0 ≤ x) :
    ‖(↑(1-x) : ℂ) - ↑(exp (-x))‖ ≤ x^2 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  rw [show exp (-x)-(1-x) = exp (-x)-1+x by ring]
  simpa only [neg_zero,exp_zero,sub_zero,one_mul] using exp_second_error (le_refl (0:ℝ)) hx

def initialCubic (τ : ℝ) := max 2 (4*momentBound τ 3 + (3*τ/2)^2)

theorem initialCubic_pos (τ : ℝ) : 0 < initialCubic τ :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem LaplaceBound.cubic_initial [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (ξ : Velocity) :
    ‖fourier μ ξ - ↑(exp (-(secondForm μ ξ/2)))‖ ≤ initialCubic τ * ‖ξ‖^3 := by
  have hq : 0 ≤ secondForm μ ξ/2 := div_nonneg (secondForm_nonneg μ ξ) (by norm_num)
  rcases le_total ‖ξ‖ 1 with hx|hx
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (↑(1-secondForm μ ξ/2) : ℂ) _).trans
      ((add_le_add (h.fourier_taylor ξ) (gaussian_linear_error hq)).trans ?_)
    have hs : secondForm μ ξ/2 ≤ 3*τ/2*‖ξ‖^2 := by
      linarith only [h.finite_energy.second_le ξ,mul_le_mul_of_nonneg_right
        h.temperature_le (sq_nonneg ‖ξ‖)]
    calc
      _ ≤ 4*momentBound τ 3*‖ξ‖^3 + (3*τ/2*‖ξ‖^2)^2 := by gcongr
      _ = 4*momentBound τ 3*‖ξ‖^3 + (3*τ/2)^2*‖ξ‖^3*‖ξ‖ := by ring
      _ ≤ (4*momentBound τ 3 + (3*τ/2)^2)*‖ξ‖^3 := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hx)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  calc
    _ ≤ 2 := by linarith only [fourier_norm (μ := μ) ξ,he]
    _ ≤ initialCubic τ := le_max_left _ _
    _ ≤ _ := le_mul_of_one_le_right (initialCubic_pos τ).le (one_le_pow₀ hx)

theorem thermalFactor_norm (a : ℝ) (ξ : Velocity) :
    ‖thermalFactor a ξ‖ = exp (-a*‖ξ‖^2/2) := by
  rw [thermalFactor,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

theorem comparison_add (b : Angular) (μ : Measure Velocity) (a c t : ℝ) (ξ : Velocity) :
    comparison b (a+c) μ t ξ = comparison b a μ t ξ * thermalFactor c ξ := by
  unfold comparison gaussianWave thermalFactor quadraticProfile
  rw [← Complex.ofReal_mul,← exp_add]
  congr 2
  ring

theorem LaplaceBound.heated_initial [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : 0 < a) (b : Angular) (ξ : Velocity) :
    ‖fourier (μ ∗ thermalLaw hb) ξ - comparison b a μ 0 ξ‖ ≤ initialCubic τ * ‖ξ‖^3 := by
  have he := comparison_add b μ 0 a 0 ξ
  simp only [zero_add,comparison,gaussianWave,quadratic_initial,zero_mul] at he
  rw [fourier_conv,fourier_thermal,comparison,gaussianWave,quadratic_initial,he,← sub_mul,norm_mul]
  rw [← fourier_thermal hb]
  exact (mul_le_of_le_one_right (norm_nonneg _) (fourier_norm ξ)).trans (h.cubic_initial ξ)

end FengWangKac.Boltzmann
