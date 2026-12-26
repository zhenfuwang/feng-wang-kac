import FengWangKac.ParticleCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Radial regularization of a tangential collision flux

Differentiating a scalar function of the squared separation contributes
nothing to the pair divergence of a field tangent to relative spheres.
This allows regularization of the singular scalar factor alone.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {i j : Fin N} {V : Configuration N}

def separationSq (i j : Fin N) (V : Configuration N) := ‖V i - V j‖ ^ 2

theorem contDiff_separationSq (i j : Fin N) : ContDiff ℝ ∞ (separationSq i j) :=
  ContDiff.norm_sq ℝ ((contDiff_apply ℝ Velocity i).sub (contDiff_apply ℝ Velocity j))

theorem particleGradient_separation {ψ : ℝ → ℝ} (hij : i ≠ j)
    (hψ : DifferentiableAt ℝ ψ (separationSq i j V)) :
    particleGradient (ψ ∘ separationSq i j) i V =
      (2 * deriv ψ (separationSq i j V)) • (V i - V j) := by
  have he : HasFDerivAt (fun v => separationSq i j (Function.update V i v))
      (2 • innerSL ℝ (V i - V j)) (V i) := by
    simp only [separationSq, Function.update_self, Function.update_of_ne hij.symm]
    exact (hasStrictFDerivAt_norm_sq (V i - V j)).hasFDerivAt.comp (V i)
      ((hasFDerivAt_id (𝕜 := ℝ) (V i)).sub_const (V j))
  have h := hψ.hasDerivAt.comp_hasFDerivAt_of_eq (V i) he (by rw [Function.update_eq_self])
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  simp [two_smul]
  ring

/-- A radial scalar factor commutes with either particle divergence for
tangential fields, at all points where both factors are differentiable. -/
theorem particleDivergence_separation {ψ : ℝ → ℝ} {X : Configuration N → Velocity}
    (hij : i ≠ j) (hψ : DifferentiableAt ℝ ψ (separationSq i j V))
    (hX : DifferentiableAt ℝ X V) (ho : ⟪V i - V j, X V⟫_ℝ = 0) :
    particleDivergence (fun W => ψ (separationSq i j W) • X W) i V =
      ψ (separationSq i j V) * particleDivergence X i V := by
  have hd := hψ.comp V ((contDiff_separationSq i j).differentiable (by simp) V)
  change particleDivergence (fun W => (ψ ∘ separationSq i j) W • X W) i V = _
  rw [particleDivergence_smul hd hX, particleGradient_separation hij hψ,
    real_inner_smul_left, ho, mul_zero, add_zero]
  rfl

def regularWeight (ε r : ℝ) : ℝ := (√(r + ε) ^ 3)⁻¹

theorem regularWeight_diff {ε r : ℝ} (h : 0 < r + ε) :
    DifferentiableAt ℝ (regularWeight ε) r := by
  have hs := (sqrt_pos.mpr h).ne'
  exact (((differentiableAt_fun_id.add_const ε).sqrt h.ne').pow 3).inv (pow_ne_zero _ hs)

theorem contDiff_regularWeight {ε : ℝ} (he : 0 < ε) (i j : Fin N) :
    ContDiff ℝ ∞ (fun V => regularWeight ε (separationSq i j V)) := by
  have h (V : Configuration N) : 0 < separationSq i j V + ε := by
    unfold separationSq
    positivity
  exact ((((contDiff_separationSq i j).add contDiff_const).sqrt
    (fun V => (h V).ne')).pow 3).inv (fun V => pow_ne_zero _ (sqrt_pos.mpr (h V)).ne')

theorem regularWeight_zero (i j : Fin N) (V : Configuration N) :
    regularWeight 0 (separationSq i j V) = (‖V i - V j‖ ^ 3)⁻¹ := by
  simp [regularWeight, separationSq]

end FengWangKac
