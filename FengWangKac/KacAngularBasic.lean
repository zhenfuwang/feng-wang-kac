import FengWangKac.ParticleCalculus

/-!
# Angular derivatives for a pair of particles

The coordinate of the cross product is a directional derivative in
configuration space. Its direction is the infinitesimal rotation of the
relative velocity, with opposite increments at the two particles.
-/

noncomputable section
open MeasureTheory InnerProductSpace
open scoped ContDiff Matrix

namespace FengWangKac

variable {N : ℕ} {φ ψ : Configuration N → ℝ} {V : Configuration N}

/-- Angular derivative about the k-th coordinate axis of a pair. -/
def angular (φ : Configuration N → ℝ) (i j : Fin N) (k : Fin 3) (V : Configuration N) : ℝ :=
  cross (V i - V j) (particleGradient φ i V - particleGradient φ j V) k

namespace KacAngular

def axis (k : Fin 3) : Velocity := EuclideanSpace.single k 1

theorem coordinate (p z : Velocity) (k : Fin 3) :
    ⟪p,cross (axis k) z⟫_ℝ = cross z p k := by
  have he : ⟪p,cross (axis k) z⟫_ℝ = ⟪cross z p,axis k⟫_ℝ := by
    rw [real_inner_comm _ p]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    change p.ofLp ⬝ᵥ ((axis k).ofLp ⨯₃ z.ofLp) = (axis k).ofLp ⬝ᵥ (z.ofLp ⨯₃ p.ofLp)
    exact triple_product_permutation _ _ _
  rw [he]
  simp only [axis,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]

/-- Velocity component of the vector field. -/
def field (i j : Fin N) (k : Fin 3) : Configuration N →L[ℝ] Velocity :=
  (cross (axis k)).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Velocity) i) -
      ContinuousLinearMap.proj j)

theorem field_apply (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    field i j k V = cross (axis k) (V i - V j) := rfl

theorem field_orthogonal (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    ⟪V i - V j,field i j k V⟫_ℝ = 0 := by
  rw [field_apply,coordinate,cross_self_eq_zero]
  rfl

/-- Full configuration-space direction. -/
def direction (i j : Fin N) (k : Fin 3) : Configuration N →L[ℝ] Configuration N :=
  (injectionAt i - injectionAt j).comp (field i j k)

theorem direction_apply (i j : Fin N) (k : Fin 3) (V : Configuration N) :
    direction i j k V = injectionAt i (field i j k V) - injectionAt j (field i j k V) := rfl

end KacAngular

open KacAngular

theorem angular_eq_inner (φ : Configuration N → ℝ) (i j : Fin N) (k : Fin 3)
    (V : Configuration N) : angular φ i j k V =
      ⟪particleGradient φ i V - particleGradient φ j V,field i j k V⟫_ℝ :=
  (coordinate _ _ _).symm

theorem angular_eq_fderiv (hφ : DifferentiableAt ℝ φ V) (i j : Fin N) (k : Fin 3) :
    angular φ i j k V = fderiv ℝ φ V (direction i j k V) := by
  rw [angular_eq_inner,inner_sub_left,particleGradient_eq hφ,particleGradient_eq hφ,
    toDual_symm_apply,toDual_symm_apply,direction_apply,map_sub]
  rfl

theorem contDiff_angular (hφ : ContDiff ℝ ∞ φ) (i j : Fin N) (k : Fin 3) :
    ContDiff ℝ ∞ (angular φ i j k) := by
  simp_rw [funext (angular_eq_inner φ i j k)]
  exact ((contDiff_particleGradient hφ i).sub (contDiff_particleGradient hφ j)).inner ℝ
    (field i j k).contDiff

theorem compact_angular (hφ : Differentiable ℝ φ) (hk : HasCompactSupport φ)
    (i j : Fin N) (k : Fin 3) : HasCompactSupport (angular φ i j k) := by
  let P := particleGradient φ i - particleGradient φ j
  have hp : HasCompactSupport P :=
    (compact_particleGradient hφ hk i).sub (compact_particleGradient hφ hk j)
  refine HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport P) from hp) ?_
  intro V hv
  apply subset_tsupport P
  change particleGradient φ i V - particleGradient φ j V ≠ 0
  intro h
  exact hv (by rw [angular_eq_inner,h,inner_zero_left])

theorem angular_mul (hφ : DifferentiableAt ℝ φ V) (hψ : DifferentiableAt ℝ ψ V)
    (i j : Fin N) (k : Fin 3) :
    angular (φ * ψ) i j k V = φ V * angular ψ i j k V + ψ V * angular φ i j k V := by
  rw [angular_eq_inner,angular_eq_inner,angular_eq_inner,particleGradient_mul hφ hψ,
    particleGradient_mul hφ hψ,add_sub_add_comm,← smul_sub,← smul_sub,inner_add_left,
    real_inner_smul_left,real_inner_smul_left]

end FengWangKac
