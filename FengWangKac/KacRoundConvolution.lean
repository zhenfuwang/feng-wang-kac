import FengWangKac.KacRoundGradient

/-!
# Convolution with the radial particle kernel

Local integrability suffices for a smooth convolution. The compact
support of the kernel permits all spatial differentiations and the
mass normalizations also apply to translated kernels.
-/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution

namespace FengWangKac

private theorem round_haar_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] : μ.IsNegInvariant := by infer_instance

variable {N : ℕ} {g : Configuration N → ℝ}

local instance : (volume : Measure (Configuration N)).IsNegInvariant := round_haar_neg volume

theorem KacRound.kernel_shift {a : ℝ} (ha : 0 < a) (V : Configuration N) :
    (∫ W, kernel a (V-W)) = 1 :=
  (integral_sub_left_eq_self (kernel a) volume V).trans (kernel_integral ha)

theorem roundBump_shift_mass (n : ℕ) (V : Configuration N) :
    (∫ W, roundBump n (V-W)) = 1 :=
  KacRound.kernel_shift (by positivity : 0 < (n : ℝ) + 1) V

theorem roundMajor_shift_mass (n : ℕ) (V : Configuration N) :
    (∫ W, roundMajor n (V-W)) = 1 :=
  KacRound.kernel_shift (by positivity : 0 < ((n : ℝ) + 1) / 2) V

theorem roundMollify_eq_convolution (n : ℕ) (g : Configuration N → ℝ) :
    roundMollify n g = roundBump n ⋆[lsmul ℝ ℝ,volume] g :=
  by
    funext V
    rw [convolution_lsmul_swap]
    rfl

theorem roundMollify_integrand (hg : LocallyIntegrable g volume) (n : ℕ) (V : Configuration N) :
    Integrable (fun W => roundBump n (V-W) * g W) :=
  ((roundBump_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (roundBump_smooth n).continuous hg V).integrable_swap

theorem roundMajor_integrand (hg : LocallyIntegrable g volume) (n : ℕ) (V : Configuration N) :
    Integrable (fun W => roundMajor n (V-W) * g W) :=
  ((roundMajor_compact n).convolutionExists_left (lsmul ℝ ℝ)
    (roundMajor_smooth n).continuous hg V).integrable_swap

theorem roundMollify_smooth (hg : LocallyIntegrable g volume) (n : ℕ) :
    ContDiff ℝ ∞ (roundMollify n g) := by
  rw [roundMollify_eq_convolution]
  exact (roundBump_compact n).contDiff_convolution_left _ (roundBump_smooth n) hg

theorem roundMollify_integrable (hg : Integrable g) (n : ℕ) : Integrable (roundMollify n g) := by
  rw [roundMollify_eq_convolution]
  exact (roundBump_integrable n).integrable_convolution _ hg

theorem roundMollify_integral (hg : Integrable g) (n : ℕ) :
    (∫ V, roundMollify n g V) = ∫ V, g V := by
  rw [roundMollify_eq_convolution,integral_convolution _ (roundBump_integrable n) hg,
    roundBump_integral,lsmul_apply,one_smul]

end FengWangKac
