import FengWangKac.KacAngularTranslate
import FengWangKac.KacRoundConvolution

/-!
# Differentiation of a radial convolution

At each observation point the angular direction can be frozen for the
first derivative. In the second derivative its variation contributes
one additional term. Both terms can be passed under the integral without
differentiating the density.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff Convolution

namespace FengWangKac

open KacAngular Bernstein

variable {N : ℕ} {ρ g : Configuration N → ℝ}

namespace KacAngular

def convolve (ρ g : Configuration N → ℝ) (V : Configuration N) :=
  ∫ W, ρ (V-W) * g W

theorem convolve_D (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (hg : Integrable g)
    (p : Configuration N) :
    D p (convolve ρ g) = convolve (D p ρ) g := by
  funext V
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hc : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hd := hk.hasFDerivAt_convolution_right L hg.locallyIntegrable hc V
  change fderiv ℝ (g ⋆[L] ρ) V p = _
  rw [hd.fderiv, convolution_precompR_apply L hg.locallyIntegrable (hk.fderiv ℝ)
    (hc.continuous_fderiv le_rfl)]
  rfl

theorem convolve_integrable (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hg : Integrable g) (V : Configuration N) :
    Integrable (fun W => ρ (V-W) * g W) :=
  hk.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ).flip
    hg.locallyIntegrable hρ.continuous V

end KacAngular

theorem angular_roundMollify (hi : Integrable g) (n : ℕ) (i j : Fin N) (k : Fin 3)
    (V : Configuration N) :
    angular (roundMollify n g) i j k V =
      ∫ W, angular (fun U => roundBump n (U-W)) i j k V * g W := by
  rw [angular_eq_fderiv ((roundMollify_smooth hi.locallyIntegrable n).differentiable (by simp) V)]
  change D (direction i j k V) (convolve (roundBump n) g) V = _
  rw [convolve_D (roundBump_smooth n) (roundBump_compact n) hi]
  simp_rw [left_D ((roundBump_smooth n).differentiable (by simp))]
  rfl

theorem integrable_angular_roundMollify (hi : Integrable g) (n : ℕ) (i j : Fin N) (k : Fin 3)
    (V : Configuration N) :
    Integrable (fun W => angular (fun U => roundBump n (U-W)) i j k V * g W) := by
  simp_rw [left_D ((roundBump_smooth n).differentiable (by simp))]
  exact convolve_integrable (smooth_D (roundBump_smooth n) _)
    ((roundBump_compact n).fderiv_apply ℝ _) hi V

end FengWangKac
