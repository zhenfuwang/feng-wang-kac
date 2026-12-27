import FengWangKac.BoltzmannCubicRelaxation

/-! # Recovering the exact second moment from a global cubic estimate -/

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

theorem secondForm_smul (μ : Measure Velocity) (r : ℝ) (ξ : Velocity) :
    secondForm μ (r • ξ) = r^2 * secondForm μ ξ := by
  simp only [secondForm,real_inner_smul_right,mul_pow,integral_const_mul]

theorem quadratic_smul (b : Angular) (a : ℝ) (μ : Measure Velocity) (t r : ℝ) (ξ : Velocity) :
    quadraticProfile b a μ t (r • ξ) = r^2*quadraticProfile b a μ t ξ := by
  rw [quadraticProfile,anisotropy,secondForm_smul,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,quadraticProfile,anisotropy]
  ring

theorem LaplaceBound.quadratic_error [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hq : ∀ ξ, 0 ≤ q ξ)
    (hc : ∀ ξ, ‖fourier μ ξ - gaussianWave q ξ‖ ≤ C * ‖ξ‖^3) (ξ : Velocity) :
    |q ξ - secondForm μ ξ / 2| ≤ (4*momentBound τ 3+C)*‖ξ‖^3 + (q ξ)^2 := by
  have h₁ := h.fourier_taylor ξ
  rw [norm_sub_rev] at h₁
  have h₂ := gaussian_linear_error (hq ξ)
  rw [norm_sub_rev] at h₂
  rw [show q ξ - secondForm μ ξ/2 = (1-secondForm μ ξ/2) - (1-q ξ) by ring,
    ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gaussianWave q ξ) _).trans (add_le_add ?_ h₂)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (fourier μ ξ) _).trans (add_le_add h₁ (hc ξ))

theorem LaplaceBound.identify_quadratic [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hq : ∀ ξ, 0 ≤ q ξ) (hs : ∀ (r : ℝ) ξ, q (r • ξ) = r^2*q ξ)
    (hc : ∀ ξ, ‖fourier μ ξ - gaussianWave q ξ‖ ≤ C * ‖ξ‖^3) (ξ : Velocity) :
    secondForm μ ξ = 2*q ξ := by
  let f := fun r : ℝ => (4*momentBound τ 3+C)*‖ξ‖^3*r + r^2*(q ξ)^2
  have he : Continuous f := by unfold f; fun_prop
  have h₀ : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt,f] using (he.continuousWithinAt (s := Ioi 0) (x := 0))
  have hv : |q ξ - secondForm μ ξ/2| ≤ 0 := by
    refine ge_of_tendsto h₀ ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    have he' := h.quadratic_error hq hc (r • ξ)
    rw [hs,secondForm_smul,norm_smul,Real.norm_of_nonneg hr.le,
      mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)] at he'
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    exact he'.trans_eq (by unfold f; ring)
  linarith only [sub_eq_zero.mp (abs_nonpos_iff.mp hv)]

end FengWangKac.Boltzmann
