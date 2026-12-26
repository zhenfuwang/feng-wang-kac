import FengWangKac.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Smooth approximate identities on configuration space

The kernel has integral one, is nonnegative and even, and has support
in the configuration ball of radius 1/(n+1). Its convolution is written
with the spatial argument on the kernel to facilitate differentiation.
-/

noncomputable section
open MeasureTheory Filter Metric ContinuousLinearMap
open scoped ContDiff Topology Convolution

namespace FengWangKac

private theorem haar_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] : μ.IsNegInvariant := by infer_instance

variable {N : ℕ}

local instance : (volume : Measure (Configuration N)).IsNegInvariant := haar_neg volume

private def particleProfile (N n : ℕ) : ContDiffBump (0 : Configuration N) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- Normalized smooth particle kernel for the product Lebesgue measure. -/
def particleBump (n : ℕ) : Configuration N → ℝ := (particleProfile N n).normed volume

theorem particleBump_smooth (n : ℕ) : ContDiff ℝ ∞ (particleBump (N := N) n) :=
  (particleProfile N n).contDiff_normed

theorem particleBump_compact (n : ℕ) : HasCompactSupport (particleBump (N := N) n) :=
  (particleProfile N n).hasCompactSupport_normed

theorem particleBump_nonneg (n : ℕ) (V : Configuration N) : 0 ≤ particleBump n V :=
  (particleProfile N n).nonneg_normed V

theorem particleBump_integrable (n : ℕ) : Integrable (particleBump (N := N) n) :=
  (particleProfile N n).integrable_normed

theorem particleBump_mass (n : ℕ) : (∫ V : Configuration N, particleBump n V) = 1 :=
  (particleProfile N n).integral_normed

theorem particleBump_neg (n : ℕ) (V : Configuration N) : particleBump n (-V) = particleBump n V :=
  (particleProfile N n).normed_neg V

theorem particleBump_support (n : ℕ) :
    Function.support (particleBump (N := N) n) = ball 0 (1 / ((n : ℝ) + 1)) :=
  (particleProfile N n).support_normed_eq

theorem particleBump_tsupport (n : ℕ) :
    tsupport (particleBump (N := N) n) = closedBall 0 (1 / ((n : ℝ) + 1)) :=
  (particleProfile N n).tsupport_normed_eq

theorem particleBump_shift_mass (n : ℕ) (V : Configuration N) :
    (∫ W, particleBump n (V-W)) = 1 :=
  (integral_sub_left_eq_self (particleBump n) volume V).trans (particleBump_mass n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Configuration N → E}

/-- Convolution with the normalized bump in all particle variables. -/
def particleMollify (n : ℕ) (g : Configuration N → E) (V : Configuration N) :=
  ∫ W, particleBump n (V-W) • g W

theorem particleMollify_eq_convolution (n : ℕ) (g : Configuration N → E) :
    particleMollify n g = particleBump n ⋆[lsmul ℝ ℝ, volume] g :=
  funext fun _ => convolution_lsmul_swap.symm

theorem particleMollify_integrand (hg : LocallyIntegrable g volume) (n : ℕ) (V : Configuration N) :
    Integrable (fun W => particleBump n (V-W) • g W) :=
  ((particleBump_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (particleBump_smooth n).continuous hg V).integrable_swap

theorem particleMollify_integrable (hg : Integrable g) (n : ℕ) : Integrable (particleMollify n g) := by
  rw [particleMollify_eq_convolution]
  exact (particleBump_integrable n).integrable_convolution _ hg

theorem particleMollify_smooth (hg : LocallyIntegrable g volume) (n : ℕ) :
    ContDiff ℝ ∞ (particleMollify n g) := by
  rw [particleMollify_eq_convolution]
  exact (particleBump_compact n).contDiff_convolution_left _ (particleBump_smooth n) hg

variable [CompleteSpace E]

theorem particleMollify_integral (hg : Integrable g) (n : ℕ) :
    (∫ V, particleMollify n g V) = ∫ V, g V := by
  rw [particleMollify_eq_convolution,integral_convolution _ (particleBump_integrable n) hg,
    particleBump_mass,lsmul_apply,one_smul]

/-- Almost everywhere convergence follows from differentiation of
locally integrable functions. The ratio of the kernel radii is two. -/
theorem particleMollify_ae_tendsto (hg : LocallyIntegrable g volume) :
    ∀ᵐ V ∂volume, Tendsto (fun n => particleMollify n g V) atTop (𝓝 (g V)) := by
  simp_rw [particleMollify_eq_convolution]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := particleProfile N) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => by simp [particleProfile,two_mul]) hg

end FengWangKac
