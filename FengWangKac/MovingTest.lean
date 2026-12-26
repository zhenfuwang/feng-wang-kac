import FengWangKac.SpatialProfile

/-!
# Testing the weak equation against a moving reference

A time-dependent test uses the sum of its temporal derivative and the
spatial generator. For the logarithmic product the derivative is evaluated
using the one-particle equation in divergence form. The comparison only
requires this equation at strictly positive times.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

variable {N : ℕ}

def movingTestRate (F φ : ℝ → Configuration N → ℝ) (t : ℝ) :=
  ∫ V, (kacGenerator (φ t) V + deriv (fun r => φ r V) t) * F t V

/-- Time-dependent version of the integrated weak identity for a single test. -/
structure AdmitsMovingTest (F φ : ℝ → Configuration N → ℝ) : Prop where
  time_integrable : ∀ t, 0 ≤ t → IntervalIntegrable (movingTestRate F φ) volume 0 t
  equation : ∀ t, 0 ≤ t →
    (∫ V, φ t V * F t V) = (∫ V, φ 0 V * F 0 V) + ∫ r in (0 : ℝ)..t, movingTestRate F φ r

theorem AdmitsMovingTest.log_law {F : ℝ → Configuration N → ℝ} {f : ℝ → Velocity → ℝ}
    (htest : AdmitsMovingTest F (fun r => logTensor (f r)))
    (hp : ∀ r, 0 ≤ r → ∀ v, 0 < f r v)
    (hd : ∀ r, 0 < r → Differentiable ℝ (f r))
    (hJ : ∀ r, 0 < r → Differentiable ℝ (meanFlux (f r)))
    (he : ∀ r, 0 < r → LandauFluxEquationAt f r) : LogTensorTestLaw F f := by
  let φ := fun r => logTensor (N := N) (f r)
  have hrate (t : ℝ) (ht : 0 ≤ t) :
      (fun r => ∫ V, logTestDensity (f r) (F r) V) =ᵐ[volume.restrict (uIoc 0 t)]
        (fun r => movingTestRate F φ r / N) := by
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    unfold logTestDensity movingTestRate
    rw [integral_div]
    congr 1
    apply integral_congr_ae
    filter_upwards with V
    have h : deriv (fun s => φ s V) r = ∑ i, meanDefect (f r) (V i) :=
      ((he r hr.1).log_tensor hr.1 (hd r hr.1) hp (hJ r hr.1) V).deriv
    rw [h]
  constructor
  · intro t ht
    exact ((htest.time_integrable t ht).div_const _).congr_ae (hrate t ht).symm
  · intro t ht
    rw [referenceIntegral, referenceIntegral, htest.equation t ht, add_div,
      intervalIntegral.integral_congr_ae_restrict (hrate t ht), intervalIntegral.integral_div]

end FengWangKac
