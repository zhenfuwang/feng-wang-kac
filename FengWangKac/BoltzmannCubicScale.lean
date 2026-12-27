import FengWangKac.BoltzmannCubicGeometry
import FengWangKac.BoltzmannComparisonDefect

/-! # Uniform cubic rates controlled only by the unnormalized second angular moment -/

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

def Angular.chiThree (b : Angular) :=
  ∫ σ, b (dot pole σ) * (1-splitCubes pole σ) ∂surface

theorem chiThree_bounds (hb : b.Cutoff) :
    b.betaTwo/4 ≤ b.chiThree ∧ b.chiThree ≤ b.betaTwo/2 := by
  have he : freqAxis pole = pole := by
    apply Subtype.ext
    simpa using axis_scale pole
  haveI := angleLaw_prob hb pole
  have hi := splitCubes_integrable hb pole
  have hm := cubic_average hb pole
  rw [he] at hi
  simp only [he,unit_norm,one_pow,one_mul] at hm
  have hu := scaled_angleLaw hb pole (fun σ => 1-splitCubes pole σ)
  rw [integral_sub (integrable_const _) hi,
    show (∫ _ : Direction, (1:ℝ) ∂angleLaw b pole) = 1 by simp] at hu
  simp only [smul_eq_mul] at hu
  rw [Angular.chiThree,← hu,← hb.mass_variance]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hm.2 hb.mass_pos.le]
  linarith only [mul_le_mul_of_nonneg_left hm.1 hb.mass_pos.le]

def fourierDecay (b : Angular) (t : ℝ) := exp (-(b.betaTwo/8)*t)

theorem fourierDecay_pos (b : Angular) (t : ℝ) : 0 < fourierDecay b t := exp_pos _

theorem relax_le_decay (b : Angular) (ht : 0 ≤ t) : relaxation b t ≤ fourierDecay b t :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [b.second_pos] :
    -(3*b.betaTwo/4) ≤ -(b.betaTwo/8)) ht)

theorem linear_gaussian_bound (ha : 0 < a) (x : ℝ) :
    x * exp (-(a*x^2/2)) ≤ 1+2/a := by
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  rw [add_mul,mul_add (2/a),show 2/a*(a*x^2/2) = x^2 by field_simp]
  nlinarith [sq_nonneg (x-1),show 0 ≤ 2/a by positivity,show 0 ≤ a*x^2 by positivity]

def cubicSource (a τ : ℝ) := (3*τ/2)^2*(1+2/a)

theorem cubicSource_nonneg (ha : 0 < a) (τ : ℝ) : 0 ≤ cubicSource a τ := by
  unfold cubicSource
  positivity

theorem cubic_error [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : b.Cutoff) (ht : 0 ≤ t) (ha : 0 < a) (ξ : Velocity) :
    ‖comparisonError b a μ t ξ‖ ≤
      b.betaTwo * cubicSource a τ * fourierDecay b t * ‖ξ‖^3 := by
  have hp := b.second_pos
  have hr := relaxation_pos b t
  have hR := (pow_le_of_le_one hr.le (relaxation_le b ht) (by decide : 2 ≠ 0)).trans
    (relax_le_decay b ht)
  have hτ := temperature_nonneg μ
  have hv := h.temperature_le
  have he := linear_gaussian_bound ha ‖ξ‖
  refine (comparison_error_bound h.finite_energy hb ht a ξ).trans ?_
  calc
    _ = b.betaTwo * ((3*temperature μ/2)^2*(‖ξ‖*exp (-(a*‖ξ‖^2/2)))) *
        relaxation b t ^ 2 * ‖ξ‖^3 := by ring
    _ ≤ _ := by
      unfold cubicSource
      have ht' := hτ.trans hv
      have hi := fourierDecay_pos b t
      gcongr

end FengWangKac.Boltzmann
