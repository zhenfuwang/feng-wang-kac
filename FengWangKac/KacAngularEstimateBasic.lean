import FengWangKac.KacAngularFlux
import FengWangKac.KacAngularYoung
import FengWangKac.KacRoundErrorSumBasic
import FengWangKac.SmoothParticleIntegrability

/-!
# The logarithmic test and its angular derivatives

The entropy derivative tests the equation with the local weight times
one plus the logarithm. The radial energy cutoff is invariant under
every pair rotation, so only the diagonal cutoff contributes a derivative.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {ψ : ℝ → ℝ} {u : Configuration N → ℝ}

namespace KacAngularEstimate

open SmoothParticle

def test (χ u : Configuration N → ℝ) : Configuration N → ℝ :=
  χ * (fun V => log (u V) + 1)

theorem test_smooth {χ : Configuration N → ℝ} (hc : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 < u V) : ContDiff ℝ ∞ (test χ u) :=
  hc.mul ((hu.log (fun V => (hp V).ne')).add contDiff_const)

theorem test_support (χ u : Configuration N → ℝ) :
    tsupport (test χ u) ⊆ tsupport χ :=
  tsupport_mul_subset_left (f := χ) (g := fun V => log (u V) + 1)

theorem angular_u (hu : Differentiable ℝ u) (hp : ∀ V, 0 < u V)
    (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    angular u i j k V = u V * angular (fun W => log (u W)) i j k V := by
  rw [angular_eq_inner,← field_mul hu hp,← field_mul hu hp,← smul_sub,
    real_inner_smul_left,angular_eq_inner]
  rfl

theorem angular_test (hc : ContDiff ℝ ∞ ψ) (hu : ContDiff ℝ ∞ u) (hp : ∀ V, 0 < u V)
    (m : ℕ) (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    angular (test (localEntropyWeight ψ m) u) i j k V =
      ψ (energy V) * (diagonalCutoff m V ^ 2 * angular (fun W => log (u W)) i j k V +
        2 * diagonalCutoff m V * (log (u V) + 1) * angular (diagonalCutoff m) i j k V) := by
  have hψ := hc.differentiable (by simp)
  have hw := hψ.comp ((contDiff_energy (N := N)).differentiable (by simp))
  have hz := (diagonalCutoff_smooth (N := N) m).differentiable (by simp)
  have hl := (hu.log fun W => (hp W).ne').differentiable (by simp)
  have he : angular (ψ ∘ energy) i j k V = 0 :=
    angular_radial_zero (r := fun X => 2 * deriv ψ (energy X))
      (particleGradient_comp_energy hψ) i j k V
  have hlog : angular (fun W => log (u W) + 1) i j k V =
      angular (fun W => log (u W)) i j k V := by
    rw [angular_eq_fderiv ((hl V).add_const 1), angular_eq_fderiv (hl V),
      ((hl V).hasFDerivAt.add_const 1).fderiv]
  rw [test,angular_mul ((localEntropyWeight_smooth hc m).differentiable (by simp) V)
    ((hl V).add_const 1),hlog,localEntropyWeight,sq,angular_mul (hw V) ((hz.mul hz) V),
    angular_mul (hz V) (hz V),he]
  simp only [Pi.mul_apply,Function.comp_apply]
  ring

theorem collision_angular (φ : Configuration N → ℝ) (V : Configuration N) :
    collisionForm V (gradients φ V) =
      (∑ i, ∑ j ∈ Ioi i, ∑ k, ‖V i - V j‖⁻¹ ^ 3 * angular φ i j k V ^ 2) / N := by
  unfold collisionForm
  refine congrArg (fun x : ℝ => x / N) (sum_congr rfl fun i _ => ?_)
  have hs : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hs]
  refine sum_congr rfl fun j _ => ?_
  rw [pairCost,coulomb_quadratic,EuclideanSpace.norm_sq_eq,← mul_sum,inv_pow,div_eq_inv_mul]
  simp only [Real.norm_eq_abs,sq_abs,angular,gradients]

theorem dissipation_angular (u : Configuration N → ℝ) (V : Configuration N) :
    dissipationDensity u (field u) V =
      (∑ i, ∑ j ∈ Ioi i, ∑ k, ‖V i - V j‖⁻¹ ^ 3 *
        angular (fun W => log (u W)) i j k V ^ 2 * u V) / N / N := by
  change collisionForm V (gradients (fun W => log (u W)) V) * u V / N = _
  rw [collision_angular,div_mul_eq_mul_div]
  simp only [sum_mul]

end KacAngularEstimate
end FengWangKac
