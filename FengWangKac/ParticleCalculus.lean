import FengWangKac.WeakLocalizationGenerator
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts in a particle coordinate

Smooth compactly supported vector fields have integrable particle
divergence with integral zero. The derivative is taken in the product of
velocity spaces using the coordinate injection and the real Riesz map.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {φ : Configuration N → ℝ} {X : Configuration N → Velocity}

theorem contDiff_particleGradient (hφ : ContDiff ℝ ∞ φ) (i : Fin N) :
    ContDiff ℝ ∞ (particleGradient φ i) := by
  rw [show particleGradient φ i = fun V =>
    (toDual ℝ Velocity).symm ((fderiv ℝ φ V).comp (injectionAt i)) from
      funext fun V => particleGradient_eq (hφ.differentiable (by simp) V) i]
  exact (toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

theorem compact_particleGradient (hφ : Differentiable ℝ φ) (hk : HasCompactSupport φ)
    (i : Fin N) : HasCompactSupport (particleGradient φ i) := by
  let A := fun d : Configuration N →L[ℝ] ℝ =>
    (toDual ℝ Velocity).symm (d.comp (injectionAt i))
  rw [show particleGradient φ i = A ∘ fderiv ℝ φ from funext fun V =>
    particleGradient_eq (hφ V) i]
  exact (hk.fderiv ℝ).comp_left (g := A) (by simp [A])

theorem particleGradient_apply {V : Configuration N} (hφ : DifferentiableAt ℝ φ V)
    (i : Fin N) (k : Fin 3) :
    particleGradient φ i V k =
      fderiv ℝ φ V (injectionAt i (EuclideanSpace.single k 1)) := by
  have h := EuclideanSpace.inner_single_right k (1 : ℝ) (particleGradient φ i V)
  rw [particleGradient_eq hφ] at h ⊢
  simpa only [toDual_symm_apply, ContinuousLinearMap.comp_apply, star_trivial,
    one_mul] using h.symm

private theorem contDiff_component (hX : ContDiff ℝ ∞ X) (k : Fin 3) :
    ContDiff ℝ ∞ (fun V => X V k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hX

private theorem compact_component (hk : HasCompactSupport X) (k : Fin 3) :
    HasCompactSupport (fun V => X V k) :=
  hk.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) k) (map_zero _)

theorem contDiff_particleDivergence (hX : ContDiff ℝ ∞ X) (i : Fin N) :
    ContDiff ℝ ∞ (particleDivergence X i) :=
  ContDiff.sum fun k _ =>
    contDiff_component (contDiff_particleGradient (contDiff_component hX k) i) k

theorem compact_particleDivergence (hX : ContDiff ℝ ∞ X) (hk : HasCompactSupport X)
    (i : Fin N) : HasCompactSupport (particleDivergence X i) := by
  have h (k : Fin 3) :
      HasCompactSupport (fun V => particleGradient (fun W => X W k) i V k) :=
    compact_component (compact_particleGradient
      ((contDiff_component hX k).differentiable (by simp)) (compact_component hk k) i) k
  unfold particleDivergence
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

theorem integral_particleGradient (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (i : Fin N) (k : Fin 3) : (∫ V, particleGradient φ i V k) = 0 := by
  let v := injectionAt i (EuclideanSpace.single k 1)
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hi : Integrable (fun V => fderiv ℝ φ V v) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hk)
    (differentiable_const _) hd
  simp_rw [show ∀ V, particleGradient φ i V k = fderiv ℝ φ V v from
    fun V => particleGradient_apply (hd V) i k]
  simpa using h

theorem integral_particleDivergence (hX : ContDiff ℝ ∞ X) (hk : HasCompactSupport X)
    (i : Fin N) : (∫ V, particleDivergence X i V) = 0 := by
  unfold particleDivergence
  rw [integral_finset_sum]
  · exact Finset.sum_eq_zero fun k _ =>
      integral_particleGradient (contDiff_component hX k) (compact_component hk k) i k
  · intro k _
    have hf := contDiff_component hX k
    exact (contDiff_component (contDiff_particleGradient hf i) k).continuous.integrable_of_hasCompactSupport
      (compact_component (compact_particleGradient (hf.differentiable (by simp))
        (compact_component hk k) i) k)

end FengWangKac
