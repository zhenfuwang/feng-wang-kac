import FengWangKac.PolynomialTrace
import FengWangKac.PolynomialMass
import FengWangKac.UpperBarrier
import FengWangKac.UpperInputs

/-!
# Closing the two barrier arguments from a polynomial bound

The first comparison provides a finite-time Gaussian envelope without
using the conserved mass. Once mass conservation and the trace lower
bound are available, the second comparison is uniform in time.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

structure PolynomialInputs (a : InitialBounds) (P : ℝ) (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ)
  hessian_trace : ContinuousOn (fun z : ℝ × Velocity => logHessian (u z.1) z.2) (Ici 0 ×ˢ univ)
  decay : ∀ t, 0 ≤ t → ∀ v, u t v ≤ P / bracket v ^ 7

theorem PolynomialInputs.upper_inputs (a : InitialBounds) {P : ℝ} (hP : 0 < P) :
    ∃ A > (0 : ℝ), ∃ α > (0 : ℝ), ∀ u, PolynomialInputs a P u → UpperInputs a A α u := by
  obtain ⟨C,hC,hq⟩ := polynomial_radial_upper hP
  obtain ⟨c,hc,ht⟩ := polynomial_trace_lower hP
  obtain ⟨B,hB,β,hβ,K,hK,hfinite⟩ := finite_gaussian_upper_of_polynomial a hP hC
  obtain ⟨A,hA,α,hα,huniform⟩ := gaussian_upper_of_polynomial a hP hC hc
  refine ⟨A,hA,α,hα,fun u h => ⟨h.initial,h.classical,h.smooth,h.hessian_trace,?_⟩⟩
  obtain ⟨σ,hs⟩ := h.classical
  have hp (t) (ht : 0 ≤ t) (v) : u t v ≤ P / bracket v ^ 2 :=
    (h.decay t ht v).trans (polynomial_relax_power hP (by decide) v)
  have hr (t) (ht : 0 < t) (v) : frameQuadratic (σ t v) v ≤ C / bracket v := by
    rw [hs.factor t ht]
    exact hq _ (hs.nonneg t ht.le) (h.decay t ht.le) v (hs.coeff_integrable t ht v v)
  have hm := hs.mass_of_finite_upper h.initial h.smooth hB hβ hK (hfinite u σ h.initial hs hp hr)
  have htr (t) (ht' : 0 < t) (v) :=
    ht (u t) (hs.nonneg t ht'.le) (hm t ht'.le) (h.decay t ht'.le) v
      (hs.coeff_integrable t ht' v) _ (hs.factor t ht' v)
  exact fun t ht' => ae_of_all _ (huniform u σ h.initial hs hp htr hr t ht')

end FengWangKac
