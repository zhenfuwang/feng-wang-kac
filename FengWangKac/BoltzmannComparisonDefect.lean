import FengWangKac.BoltzmannGaussianWave

/-! # Exact residual in the Fourier evolution of the moving Gaussian -/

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

def comparisonError (b : Angular) (a : ℝ) (μ : Measure Velocity) (t : ℝ) (ξ : Velocity) :=
  b.mass • ∫ σ, gaussianError (quadraticProfile b a μ t) ξ σ ∂angleLaw b (freqAxis ξ)

theorem gaussianError_integral (hb : b.Cutoff) (h : Continuous q) (ξ : Velocity) :
    (∫ σ, gaussianError q ξ σ ∂angleLaw b (freqAxis ξ)) =
      transformedGain b (gaussianWave q) (gaussianWave q) ξ - gaussianWave q ξ +
      (∫ σ, splitDiff q ξ σ ∂angleLaw b (freqAxis ξ)) • gaussianWave q ξ := by
  haveI := angleLaw_prob hb (freqAxis ξ)
  have hg := gaussianWave_continuous h
  have hi := angle_integrable hb (freqAxis ξ) (splitProduct_continuous hg hg ξ)
  have hj := (angle_integrable hb (freqAxis ξ) (splitDiff_continuous h ξ)).smul_const
    (gaussianWave q ξ)
  unfold gaussianError
  rw [integral_add (hi.sub' (integrable_const _)) hj,integral_smul_const,
    integral_sub hi (integrable_const _),
    show (∫ _ : Direction, gaussianWave q ξ ∂angleLaw b (freqAxis ξ)) = gaussianWave q ξ by simp]
  rfl

theorem comparison_derivative [SFinite μ] (h : HasEnergy μ) (hb : b.Cutoff)
    (a t : ℝ) (ξ : Velocity) :
    let G := comparison b a μ t
    HasDerivAt (fun s => comparison b a μ s ξ)
      (b.mass • (transformedGain b G G ξ - G ξ) - comparisonError b a μ t ξ) t := by
  intro G
  have hd := (quadratic_evolution h hb a t ξ).neg.exp.ofReal_comp
  rw [comparisonError,gaussianError_integral hb (quadratic_continuous h _ _ _),smul_add]
  convert hd using 1
  unfold G comparison gaussianWave
  simp only [Pi.neg_apply,sub_add_cancel_left,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_neg]
  ring

theorem comparison_error_bound (h : HasEnergy μ) (hb : b.Cutoff) (ht : 0 ≤ t) (a : ℝ)
    (ξ : Velocity) :
    ‖comparisonError b a μ t ξ‖ ≤
      b.betaTwo * relaxation b t^2 * (3*temperature μ/2)^2 * ‖ξ‖^4 * exp (-(a*‖ξ‖^2/2)) := by
  let M := exp (-(a*‖ξ‖^2/2)) * (relaxation b t^2 * (3*temperature μ/2)^2 * ‖ξ‖^4)
  have hi := (spread_integrable hb (freqAxis ξ)).const_mul M
  rw [comparisonError,norm_smul,Real.norm_of_nonneg hb.mass_pos.le]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_) hb.mass_pos.le).trans_eq ?_
  · filter_upwards with σ
    refine (gaussianError_norm (quadratic_floor b a μ ht) ξ σ).trans ?_
    unfold M
    rw [mul_assoc (exp _)]
    exact mul_le_mul_of_nonneg_left (quadratic_split_bound h b a t ξ σ) (exp_pos _).le
  rw [integral_const_mul,spread_mean hb,← hb.mass_variance]
  unfold M
  ring

end FengWangKac.Boltzmann
