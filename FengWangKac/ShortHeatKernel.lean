import FengWangKac.ShortHeatEnvelope
import FengWangKac.LandauMassFlux
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Differential identities for the heat kernel

The Gaussian score gives both the gradient and the time derivative.
Writing the latter as a divergence allows differentiation under the
integral without any derivatives of the initial density.
-/

noncomputable section
open MeasureTheory Real Set InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac.ShortHeat

variable {s : ℝ}

def score (s : ℝ) (z : Velocity) := (-(1/(2*s))) • z
def jet (s : ℝ) (z : Velocity) := kernel s z • score s z
def rate (s : ℝ) (z : Velocity) := kernel s z * (‖score s z‖^2 - 3/(2*s))

theorem score_sq (s : ℝ) (z : Velocity) : ‖score s z‖^2 = ‖z‖^2 / (4*s^2) := by
  rw [score,norm_smul,Real.norm_eq_abs,abs_neg,mul_pow,sq_abs]
  ring

theorem kernel_time (hs : 0 < s) (z : Velocity) :
    HasDerivAt (fun r => kernel r z) (rate s z) s := by
  have h := ((hasDerivAt_id' s).const_mul (4*π)).rpow_const
    (p := (-(3/2):ℝ)) (Or.inl (by positivity))
  have h' := ((hasDerivAt_const s (-‖z‖^2)).div
    ((hasDerivAt_id' s).const_mul 4) (by positivity)).exp
  convert h.mul h' using 1
  unfold rate kernel
  simp only [Pi.div_apply]
  rw [score_sq, Real.rpow_sub (by positivity), rpow_one]
  field_simp
  ring

theorem kernel_space (s : ℝ) (z : Velocity) :
    HasFDerivAt (kernel s) (toDual ℝ Velocity (jet s z)) z := by
  have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-(1/(4*s)))).exp.const_mul
    ((4 * π * s) ^ (-(3/2):ℝ)))
  simp_rw [show ∀ w : Velocity, -(1/(4*s)) * ‖w‖^2 = -‖w‖^2/(4*s) by intro w; ring] at h
  convert h using 1
  unfold jet kernel score
  rw [map_smul, map_smul]
  ext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
    toDual_apply,innerSL_apply, two_smul]
  ring

theorem score_space (s : ℝ) (z : Velocity) :
    HasFDerivAt (score s) ((-(1/(2*s))) • ContinuousLinearMap.id ℝ Velocity) z :=
  (hasFDerivAt_id (𝕜 := ℝ) z).const_smul (-(1/(2*s)))

theorem jet_diff (s : ℝ) : Differentiable ℝ (jet s) :=
  fun z => (kernel_space s z).differentiableAt.smul (score_space s z).differentiableAt

/-- The divergence is the trace of the continuous linear derivative. -/
def trace : (Velocity →L[ℝ] Velocity) →L[ℝ] ℝ where
  toFun D := ∑ i, D (EuclideanSpace.single i 1) i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]
  cont := continuous_finset_sum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp (continuous_id.clm_apply continuous_const)

theorem divergence_trace {X : Velocity → Velocity} {z : Velocity}
    (h : DifferentiableAt ℝ X z) :
    velocityDivergence X z = trace (fderiv ℝ X z) := by
  change (∑ k : Fin 3, gradient (fun w => X w k) z k) = ∑ k : Fin 3, fderiv ℝ X z (EuclideanSpace.single k 1) k
  refine Finset.sum_congr rfl ?_
  intro k _
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have he : fderiv ℝ (fun w => X w k) z = P.comp (fderiv ℝ X z) :=
    (P.hasFDerivAt.comp z h.hasFDerivAt).fderiv
  have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (fun w => X w k) z)
  rw [gradient, he] at hi ⊢
  simpa only [toDual_symm_apply, ContinuousLinearMap.comp_apply, star_trivial,
    one_mul, P] using hi.symm

theorem jet_trace (s : ℝ) (z : Velocity) : trace (fderiv ℝ (jet s) z) = rate s z := by
  have h₁ : gradient (kernel s) z = jet s z := by
    rw [gradient, (kernel_space s z).fderiv, LinearIsometryEquiv.symm_apply_apply]
  have h₂ : velocityDivergence (score s) z = -(1/(2*s))*3 := by
    rw [divergence_trace (score_space s z).differentiableAt,
      (score_space s z).fderiv, map_smul, smul_eq_mul]
    simp [trace]
  rw [← divergence_trace (jet_diff s z)]
  unfold jet
  rw [
    velocityDivergence_smul (kernel_space s z).differentiableAt
      (score_space s z).differentiableAt, h₂,h₁,jet,
    real_inner_smul_left, real_inner_self_eq_norm_sq,rate]
  ring

theorem jet_derivative_bound (hs : 0 < s) (z : Velocity) :
    ‖fderiv ℝ (jet s) z‖ ≤ kernel s z * (1/(2*s) + ‖score s z‖ ^ 2) := by
  unfold jet
  rw [fderiv_fun_smul (kernel_space s z).differentiableAt (score_space s z).differentiableAt,
    (kernel_space s z).fderiv, (score_space s z).fderiv]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    (toDual ℝ Velocity).norm_map, jet,norm_smul, Real.norm_of_nonneg (kernel_pos hs z).le,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), ContinuousLinearMap.norm_id]
  ring

end FengWangKac.ShortHeat
