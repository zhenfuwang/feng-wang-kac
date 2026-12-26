import FengWangKac.KacRoundScale

/-!
# Radial particle mollifiers

Both kernels have unit mass. The larger kernel has twice the radius
of the first, and is constant on its support. The radial gradient
coefficient of the first kernel is independent of the chosen particle.
-/

noncomputable section
open MeasureTheory Metric
open scoped ContDiff

namespace FengWangKac

open KacRound

variable {N : ℕ}

/-- A smooth radial probability density supported at scale 1/(n+1). -/
def roundBump (n : ℕ) : Configuration N → ℝ := kernel ((n : ℝ) + 1)

/-- The same radial density at twice the scale, for gradient estimates. -/
def roundMajor (n : ℕ) : Configuration N → ℝ := kernel (((n : ℝ) + 1) / 2)

theorem roundBump_smooth (n : ℕ) : ContDiff ℝ ∞ (roundBump (N := N) n) :=
  scaled_smooth _ _

theorem roundBump_compact (n : ℕ) : HasCompactSupport (roundBump (N := N) n) :=
  scaled_compact _ (by positivity : 0 < (n : ℝ) + 1)

theorem roundBump_nonneg (n : ℕ) (V : Configuration N) : 0 ≤ roundBump n V :=
  kernel_nonneg (by positivity : 0 < (n : ℝ) + 1) V

theorem roundBump_integral (n : ℕ) : (∫ V : Configuration N, roundBump n V) = 1 :=
  kernel_integral (by positivity : 0 < (n : ℝ) + 1)

theorem roundBump_integrable (n : ℕ) : Integrable (roundBump (N := N) n) :=
  (roundBump_smooth n).continuous.integrable_of_hasCompactSupport (roundBump_compact n)

theorem roundBump_tsupport (n : ℕ) :
    tsupport (roundBump (N := N) n) ⊆ closedBall 0 (1 / ((n : ℝ) + 1)) :=
  scaled_tsupport _ (by positivity)

theorem roundBump_neg (n : ℕ) (V : Configuration N) : roundBump n (-V) = roundBump n V :=
  kernel_neg _ _

theorem roundMajor_smooth (n : ℕ) : ContDiff ℝ ∞ (roundMajor (N := N) n) :=
  scaled_smooth _ _

theorem roundMajor_compact (n : ℕ) : HasCompactSupport (roundMajor (N := N) n) :=
  scaled_compact _ (by positivity : 0 < ((n : ℝ) + 1) / 2)

theorem roundMajor_nonneg (n : ℕ) (V : Configuration N) : 0 ≤ roundMajor n V :=
  kernel_nonneg (by positivity : 0 < ((n : ℝ) + 1) / 2) V

theorem roundMajor_integral (n : ℕ) : (∫ V : Configuration N, roundMajor n V) = 1 :=
  kernel_integral (by positivity : 0 < ((n : ℝ) + 1) / 2)

theorem roundMajor_integrable (n : ℕ) : Integrable (roundMajor (N := N) n) :=
  (roundMajor_smooth n).continuous.integrable_of_hasCompactSupport (roundMajor_compact n)

theorem roundMajor_tsupport (n : ℕ) :
    tsupport (roundMajor (N := N) n) ⊆ closedBall 0 (2 / ((n : ℝ) + 1)) := by
  rw [show 2 / ((n : ℝ) + 1) = 1 / (((n : ℝ) + 1) / 2) by field_simp]
  exact scaled_tsupport _ (by positivity)

theorem roundMajor_neg (n : ℕ) (V : Configuration N) : roundMajor n (-V) = roundMajor n V :=
  kernel_neg _ _

/-- In the particle gradient the same scalar multiplies each particle velocity. -/
def roundDerivative (n : ℕ) (V : Configuration N) :=
  let a := (n : ℝ) + 1
  2 * (gain N a * (deriv profile (a ^ 2 * (energy V - N)) * a ^ 2))

theorem particleGradient_roundBump (n : ℕ) (i : Fin N) (V : Configuration N) :
    particleGradient (roundBump n) i V = roundDerivative n V • V i := by
  let a := (n : ℝ) + 1
  let ψ := fun t : ℝ => gain N a * profile (a ^ 2 * (t - N))
  have hd (t : ℝ) : HasDerivAt ψ
      (gain N a * (deriv profile (a ^ 2 * (t - N)) * a ^ 2)) t := by
    have ht : HasDerivAt (fun s : ℝ => a ^ 2 * (s - N)) (a ^ 2) t := by
      simpa only [mul_one] using (((hasDerivAt_id' t).sub_const (N : ℝ)).const_mul (a ^ 2))
    have hb : ContDiff ℝ ∞ profile := profile.contDiff
    exact (((hb.differentiable (by simp) _).hasDerivAt.comp t ht).const_mul _)
  change particleGradient (ψ ∘ energy) i V = _
  rw [particleGradient_comp_energy (fun t => (hd t).differentiableAt), (hd _).deriv]
  rfl

/-- Convolution against the normalized radial kernel. -/
def roundMollify (n : ℕ) (g : Configuration N → ℝ) (V : Configuration N) :=
  ∫ W, roundBump n (V - W) * g W

end FengWangKac
