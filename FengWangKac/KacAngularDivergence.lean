import FengWangKac.KacAngularBasic

/-!
# Divergence and integration by parts for pair rotations

The coefficient of each angular derivative is divergence free in every
particle coordinate. Consequently the angular derivative of a test is
the difference of two particle divergences. This gives skew symmetry on
smooth tests as soon as one of the two tests has compact support.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {φ ψ : Configuration N → ℝ} {V : Configuration N}

namespace KacAngular

private theorem axis_coordinate_zero (k m : Fin 3) : cross (axis k) (axis m) m = 0 := by
  have h := coordinate (axis m) (axis m) k
  rw [cross_self_eq_zero,real_inner_comm] at h
  simpa only [axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,
    one_mul] using h

private theorem injection_value (a b : Fin N) (v : Velocity) :
    injectionAt a v b = if b = a then v else 0 := by
  by_cases h : b = a
  · subst b
    simp [injectionAt]
  · simp [injectionAt,h]

theorem field_divergence (i j : Fin N) (k : Fin 3) (a : Fin N) (V : Configuration N) :
    particleDivergence (field i j k) a V = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  let L := (EuclideanSpace.proj (𝕜 := ℝ) m).comp (field i j k)
  change particleGradient L a V m = 0
  rw [particleGradient_apply L.differentiableAt,L.hasFDerivAt.fderiv]
  change field i j k (injectionAt a (axis m)) m = 0
  rw [field_apply,injection_value,injection_value,map_sub]
  split_ifs <;> simp [axis_coordinate_zero]

theorem angular_divergence (hd : DifferentiableAt ℝ φ V) (i j : Fin N) (k : Fin 3) :
    particleDivergence (fun W => φ W • field i j k W) i V -
      particleDivergence (fun W => φ W • field i j k W) j V = angular φ i j k V := by
  have hx : DifferentiableAt ℝ (field i j k) V := (field i j k).differentiableAt
  rw [particleDivergence_smul hd hx,particleDivergence_smul hd hx,field_divergence,
    field_divergence,mul_zero,zero_add,zero_add,← inner_sub_left,angular_eq_inner]

end KacAngular

open KacAngular

theorem integral_angular (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (i j : Fin N) (k : Fin 3) : (∫ V, angular φ i j k V) = 0 := by
  let X := fun V => φ V • field i j k V
  have hX : ContDiff ℝ ∞ X := hφ.smul (field i j k).contDiff
  have hXk : HasCompactSupport X := hk.smul_right
  have hi (a : Fin N) : Integrable (particleDivergence X a) :=
    (contDiff_particleDivergence hX a).continuous.integrable_of_hasCompactSupport
      (compact_particleDivergence hX hXk a)
  have he (V : Configuration N) : angular φ i j k V =
      particleDivergence X i V - particleDivergence X j V :=
    (angular_divergence (hφ.differentiable (by simp) V) i j k).symm
  simp_rw [he]
  rw [integral_sub (hi i) (hi j),integral_particleDivergence hX hXk i,
    integral_particleDivergence hX hXk j,sub_zero]

/-- A single compact factor suffices in the angular integration by parts formula. -/
theorem integral_angular_mul (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (i j : Fin N) (k : Fin 3) :
    (∫ V, angular φ i j k V * ψ V) = -(∫ V, φ V * angular ψ i j k V) := by
  have hd := hφ.differentiable (by simp)
  have hd' := hψ.differentiable (by simp)
  have he := integral_angular (hψ.mul hφ) hk.mul_left i j k
  have hi : Integrable (fun V => angular φ i j k V * ψ V) :=
    ((contDiff_angular hφ i j k).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
      (compact_angular hd hk i j k).mul_right
  have hj : Integrable (fun V => φ V * angular ψ i j k V) :=
    (hφ.continuous.mul (contDiff_angular hψ i j k).continuous).integrable_of_hasCompactSupport
      hk.mul_right
  have eq (V : Configuration N) : angular (fun W => ψ W * φ W) i j k V =
      angular φ i j k V * ψ V + φ V * angular ψ i j k V := by
    change angular (ψ * φ) i j k V = _
    rw [angular_mul (hd' V) (hd V),mul_comm (ψ V)]
  simp_rw [eq] at he
  rw [integral_add hi hj] at he
  exact eq_neg_of_add_eq_zero_left he

end FengWangKac
