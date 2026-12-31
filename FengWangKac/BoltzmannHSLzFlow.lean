import FengWangKac.BoltzmannCurvatureUniversal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Rotation derivatives under surface integration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


local instance frameStar : ContinuousStar VelocityEnd :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

def twist (X : Velocity) : VelocityEnd := (cross X).toContinuousLinearMap

theorem skew_twist (X : Velocity) (t : ℝ) :
    t • twist X ∈ skewAdjoint VelocityEnd := by
  rw [skewAdjoint.mem_iff,ContinuousLinearMap.star_eq_adjoint]
  ext1 v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    inner_neg_left,real_inner_smul_left,real_inner_smul_right]
  change t * ⟪v,cross X w⟫_ℝ = -(t * ⟪cross X v,w⟫_ℝ)
  have h := Curvature.ortho_right X (v+w)
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Curvature.ortho_right,
    Curvature.ortho_right,real_inner_comm v (cross X w)] at h
  linarith [congrArg (t * ·) h]

def flow (X : Velocity) (t : ℝ) : Frame :=
  ⟨NormedSpace.exp ℝ (t • twist X),NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℝ
    (skew_twist X t)⟩

theorem flow_deriv (X v : Velocity) (t : ℝ) :
    HasDerivAt (fun s => frameMap (flow X s) v) (cross X (frameMap (flow X t) v)) t := by
  have hd := (hasDerivAt_exp_smul_const' (twist X) t).clm_apply (hasDerivAt_const t v)
  rw [map_zero,add_zero,ContinuousLinearMap.mul_apply] at hd
  exact hd

theorem rot_cont (X : Velocity) (t : ℝ) : Continuous (rotate (flow X t)) :=
  rotate_continuous.comp (continuous_const.prodMk continuous_id)

/-- A directional derivative along a fixed infinitesimal rotation has zero
integral against the full surface measure. -/
theorem rotational_zero {F G : Direction → ℝ} (X : Velocity)
    (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ e : Direction, ∀ t : ℝ,
      HasDerivAt (fun s => F (rotate (flow X s) e)) (G (rotate (flow X t) e)) t) :
    (∫ e, G e ∂surface) = 0 := by
  let U := fun t e => F (rotate (flow X t) e)
  let V := fun t e => G (rotate (flow X t) e)
  have hu (t : ℝ) : Continuous (U t) := hF.comp (rot_cont _ _)
  have hv (t : ℝ) : Continuous (V t) := hG.comp (rot_cont _ _)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hi : Integrable (U 0) surface :=
    (hu _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := V) (x₀ := (0:ℝ)) (bound := fun _ => M) zero_lt_one
    (Eventually.of_forall fun t => (hu t).aestronglyMeasurable) hi (hv _).aestronglyMeasurable
    (ae_of_all _ fun e t _ => hM (rotate (flow X t) e) (mem_univ _)) (integrable_const _)
    (ae_of_all _ fun e t _ => hd e t)
  have he (t : ℝ) : (∫ e, U t e ∂surface) = ∫ e, F e ∂surface :=
    (turn_preserving (frameMap (flow X t))).integral_comp' F
  have hg : (∫ e, V 0 e ∂surface) = ∫ e, G e ∂surface :=
    (turn_preserving (frameMap (flow X 0))).integral_comp' G
  have hh := hz.2
  simp_rw [he,hg] at hh
  exact hh.unique (hasDerivAt_const _ _)

end Fisher.LocalCap
end FengWangKac.Boltzmann
