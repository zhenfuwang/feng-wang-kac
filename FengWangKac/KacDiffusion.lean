import FengWangKac.BernsteinFrame
import FengWangKac.GeneratorIntegral
import FengWangKac.LandauBilinear
import FengWangKac.MomentRadialDecay

/-!
# The conservative stochastic coefficients of Section 1.2

The positive square root is the orthogonal projection onto the plane
perpendicular to the separation, scaled by the inverse square root of
its length. The convention at zero is the zero matrix. In the stochastic
system opposite signs are attached to the two ends of each noise. The
identities here concern coefficients, independently of any construction
of sample paths.
-/

noncomputable section
open Real Finset InnerProductSpace

namespace FengWangKac.KacDiffusion

/-- The positive square root of the Coulomb matrix. -/
def sigma (z : Velocity) : Velocity →L[ℝ] Velocity :=
  √‖z‖ • (coulomb_linearMap_apply z).choose.toContinuousLinearMap

theorem sigma_apply (z p : Velocity) : sigma z p = √‖z‖ • coulomb z p := by
  exact congrArg (fun x : Velocity => √‖z‖ • x) ((coulomb_linearMap_apply z).choose_spec p)

theorem sigma_even (z : Velocity) : sigma (-z) = sigma z := by
  ext p : 1
  rw [sigma_apply,sigma_apply,norm_neg,coulomb_even]

theorem sigma_symmetric (z p q : Velocity) :
    ⟪p,sigma z q⟫_ℝ = ⟪sigma z p,q⟫_ℝ := by
  rw [sigma_apply,sigma_apply,real_inner_smul_left,real_inner_smul_right,coulomb_symmetric]

theorem sigma_nonneg (z p : Velocity) : 0 ≤ ⟪p,sigma z p⟫_ℝ := by
  rw [sigma_apply,real_inner_smul_right]
  exact mul_nonneg (sqrt_nonneg _) (coulomb_nonneg _ _)

theorem sigma_tangent (z p : Velocity) : ⟪z,sigma z p⟫_ℝ = 0 := by
  rw [sigma_apply,real_inner_smul_right,coulomb_orthogonal,mul_zero]

theorem sigma_square (z p : Velocity) : sigma z (sigma z p) = coulomb z p := by
  by_cases hz : z = 0
  · simp [hz,sigma_apply]
  have he : coulomb z (coulomb z p) = ‖z‖⁻¹ • coulomb z p := by
    rw [coulomb,coulomb_orthogonal,zero_div,zero_smul,sub_zero]
  rw [sigma_apply z p,map_smul,sigma_apply,he,smul_smul,Real.mul_self_sqrt (norm_nonneg _),
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]

theorem sigma_covariance (z p q : Velocity) :
    ⟪sigma z p,sigma z q⟫_ℝ = ⟪p,coulomb z q⟫_ℝ := by
  rw [← sigma_symmetric,sigma_square]

def axis (k : Fin 3) : Velocity := EuclideanSpace.single k 1

theorem sigma_trace (z : Velocity) : (∑ k, ‖sigma z (axis k)‖ ^ 2) = 2 / ‖z‖ := by
  simp_rw [← real_inner_self_eq_norm_sq,sigma_covariance]
  exact coulomb_trace z

theorem contraction (z : Velocity) (H : Velocity →L[ℝ] Velocity) :
    (∑ k, ⟪H (sigma z (axis k)),sigma z (axis k)⟫_ℝ) =
      ∑ k, ⟪H (axis k),coulomb z (axis k)⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (k) : e k = axis k := EuclideanSpace.basisFun_apply _ _ _
  have hb (p q : Velocity) :
      frameBilinear (fun k => sigma z (axis k)) p q = ⟪p,coulomb z q⟫_ℝ := by
    rw [← sigma_covariance,← e.sum_inner_mul_inner]
    unfold frameBilinear
    exact sum_congr rfl fun k _ => by
      rw [he,sigma_symmetric,sigma_symmetric,real_inner_comm (sigma z q)]
  exact (Bernstein.frame_hessian_expand e (fun k => sigma z (axis k)) H).trans
    (sum_congr rfl fun k _ => by rw [hb,he])

/-- The drift b is the divergence of the Coulomb matrix away from zero. -/
def drift (z : Velocity) := (-2 / ‖z‖ ^ 3) • z

theorem drift_odd (z : Velocity) : drift (-z) = -drift z := by simp [drift]

theorem energy_cancellation (z : Velocity) :
    ⟪z,drift z⟫_ℝ + ∑ k, ‖sigma z (axis k)‖ ^ 2 = 0 := by
  rw [sigma_trace,drift,real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases hz : z = 0
  · simp [hz]
  have hn := norm_ne_zero_iff.mpr hz
  field_simp
  ring

/-- One particle's drift in the pair, including the particle scaling. -/
def pairDrift (N : ℕ) (z : Velocity) := (2 / (N:ℝ)) • drift z

/-- One column of the noise for the positive end of an unordered pair. -/
def pairNoise (N : ℕ) (z : Velocity) (k : Fin 3) :=
  (√2 / √(N:ℝ)) • sigma z (axis k)

theorem scale_square (N : ℕ) : (√2 / √(N:ℝ)) ^ 2 = 2 / (N:ℝ) := by
  rw [div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (Nat.cast_nonneg _)]

theorem pair_momentum (N : ℕ) (v w : Velocity) :
    pairDrift N (v-w) + pairDrift N (w-v) = 0 ∧
    ∀ k, pairNoise N (v-w) k - pairNoise N (w-v) k = 0 := by
  rw [← neg_sub v w]
  simp only [pairDrift,pairNoise,drift_odd,sigma_even,smul_neg,add_neg_cancel,sub_self,
    forall_const,and_self]

/-- The coefficient of every Brownian increment in the kinetic energy vanishes. -/
theorem pair_energy_noise (N : ℕ) (v w : Velocity) (k : Fin 3) :
    ⟪v,pairNoise N (v-w) k⟫_ℝ - ⟪w,pairNoise N (w-v) k⟫_ℝ = 0 := by
  rw [pairNoise,pairNoise,← neg_sub v w,sigma_even,← inner_sub_left,real_inner_smul_right,
    sigma_tangent,mul_zero]

/-- Applied to the sum of the two squared speeds, the drift cancels the
quadratic variation of the three noise columns at both particles. -/
theorem pair_energy_drift (N : ℕ) (v w : Velocity) :
    2 * (⟪v,pairDrift N (v-w)⟫_ℝ + ⟪w,pairDrift N (w-v)⟫_ℝ) +
    (∑ k, (‖pairNoise N (v-w) k‖ ^ 2 + ‖-pairNoise N (w-v) k‖ ^ 2)) = 0 := by
  simp only [pairDrift,pairNoise,← neg_sub v w,drift_odd,sigma_even,smul_neg,
    inner_neg_right,← sub_eq_add_neg,real_inner_smul_right,norm_neg,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,scale_square,sum_add_distrib,← mul_sum]
  rw [← mul_sub,← inner_sub_left,← two_mul,← mul_add,← mul_add,energy_cancellation,
    mul_zero,mul_zero]

end FengWangKac.KacDiffusion
