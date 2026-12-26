import FengWangKac.CoulombTraceBilinear
import FengWangKac.ReferenceEvolution

/-!
# The leading defect for an anisotropic Gaussian

The matrix of the negative log-Hessian is a scalar plus a positive
rank-one projection. At a collision the trace-free part produces a
signed inverse-distance singularity. The radial part cancels exactly.
-/

noncomputable section

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.DefectObstruction

def axis : Velocity := EuclideanSpace.single 0 1

@[simp] theorem norm_axis : ‖axis‖ = 1 := by simp [axis]

/-- An anisotropic centered Gaussian score, with precision eigenvalues a+b,a,a. -/
def score (a b : ℝ) (v : Velocity) : Velocity :=
  (-a) • v + (-b * ⟪v,axis⟫_ℝ) • axis

/-- The trace-free angular factor, including its singular radial scale. -/
def leading (z : Velocity) : ℝ := (3 * ⟪z,axis⟫_ℝ ^ 2 - ‖z‖ ^ 2) / ‖z‖ ^ 3

variable {f : Velocity → ℝ} {a b : ℝ} {v w : Velocity}

private theorem flux_eq (hf : logGradient f = score a b) (v w : Velocity) :
    collisionFlux f v w = (-b * ⟪v-w,axis⟫_ℝ) • coulomb (v-w) axis := by
  have he : logGradient f v - logGradient f w = score a b (v-w) := by
    rw [hf]
    simp only [score, inner_sub_left]
    module
  obtain ⟨A,hA⟩ := coulomb_linearMap_apply (v-w)
  rw [collisionFlux, he, ← hA, score, map_add, map_smul, map_smul, hA, coulomb_radial,
    smul_zero, zero_add, hA]

private theorem column_diff {z : Velocity} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun x => coulomb x axis) z := by
  have hid := differentiableAt_fun_id (𝕜 := ℝ) (x := z)
  have hp := differentiableAt_const (𝕜 := ℝ) (x := z) axis
  have hn := hid.norm ℝ hz
  have hn₀ := norm_ne_zero_iff.mpr hz
  exact (hn.inv hn₀).smul
    (hp.sub (((hid.inner ℝ hp).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 hn₀))).smul hid))

private theorem column_div (hv : v ≠ w) :
    velocityDivergence (fun x => coulomb (x-w) axis) v = -2 * coulombScalar axis (v-w) := by
  rw [← coulomb_kernel_trace axis (sub_ne_zero.mpr hv), velocityDivergence]
  refine Finset.sum_congr rfl ?_
  intro i _
  let proj := EuclideanSpace.proj (𝕜 := ℝ) i
  have hd := proj.differentiableAt.comp (v-w) (column_diff (sub_ne_zero.mpr hv))
  have hi := EuclideanSpace.inner_single_right i (1 : ℝ)
    (gradient (fun x => coulomb (x-w) axis i) v)
  have hc := hd.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const w)
  change HasFDerivAt (fun x => coulomb (x-w) axis i) _ v at hc
  have he (x : Velocity) : ⟪EuclideanSpace.single i 1,coulomb x axis⟫_ℝ =
      proj (coulomb x axis) := by rw [real_inner_comm, EuclideanSpace.inner_single_right]; simp [proj]
  simp_rw [he]
  rw [gradient, hc.fderiv] at hi ⊢
  simpa only [toDual_symm_apply, star_trivial, one_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Function.comp_def] using hi.symm

private theorem prefactor (b : ℝ) (v w : Velocity) :
    HasGradientAt (fun x => -b * ⟪x-w,axis⟫_ℝ) ((-b) • axis) v := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  have hd := (toDual ℝ Velocity axis).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const w)
  simpa only [Function.comp_def, id, toDual_apply, real_inner_comm axis,
    ContinuousLinearMap.comp_id, smul_eq_mul] using hd.const_mul (-b)

theorem divergence (hf : logGradient f = score a b) (hv : v ≠ w) :
    velocityDivergence (fun x => collisionFlux f x w) v = b * leading (v-w) := by
  have hz := sub_ne_zero.mpr hv
  have hd : DifferentiableAt ℝ (fun x => coulomb (x-w) axis) v :=
    (column_diff hz).comp v ((differentiableAt_fun_id).sub_const w)
  simp_rw [flux_eq hf]
  rw [velocityDivergence_smul (prefactor b v w).hasFDerivAt.differentiableAt hd,
    column_div hv, (prefactor b v w).gradient, real_inner_smul_left, coulomb_quadratic,
    cross_norm_sq, norm_axis, coulombScalar, leading]
  ring

theorem pair_defect (hf : logGradient f = score a b) (hv : v ≠ w) :
    pairDefect f v w = 2 * b * leading (v-w) +
      ⟪collisionFlux f v w,logGradient f v - logGradient f w⟫_ℝ := by
  have he : leading (w-v) = leading (v-w) := by
    rw [← neg_sub v w, leading, leading, inner_neg_left, norm_neg, neg_sq]
  rw [pairDefect_eq, divergence hf hv, divergence hf hv.symm, he]
  ring

theorem two_particle_defect (hf : logGradient f = score a b) (V : Configuration 2)
    (hv : V 0 ≠ V 1) :
    meanFieldDefect f V = b / 2 * leading (V 0 - V 1) +
      (⟪collisionFlux f (V 0) (V 1),logGradient f (V 0) - logGradient f (V 1)⟫_ℝ / 4 -
        (meanDefect f (V 0) + meanDefect f (V 1)) / 2) := by
  have h₀ : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h₁ : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [meanFieldDefect, Fin.sum_univ_two, Fin.sum_univ_two, h₀, h₁, Finset.sum_singleton,
    Finset.sum_empty, pair_defect hf hv]
  norm_num
  ring

end FengWangKac.DefectObstruction
