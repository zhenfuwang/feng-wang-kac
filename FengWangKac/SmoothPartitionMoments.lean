import FengWangKac.SmoothPartition
import FengWangKac.FluxCutoff

/-!
# Smoothness and derivative bounds for the weighted moments

Write the thirteen observables as polynomials in (1/⟨v⟩, v/⟨v⟩).
Both this pair and its first directional derivative admit bounded
representations on a compact set. Applying the mean value theorem there
gives uniform Lipschitz control of the derivative of the observables.
-/

noncomputable section

open Real Set Metric
open scoped InnerProductSpace ContDiff

namespace FengWangKac

/-- All the weighted observables, as a single map to moment space. -/
def momentMap (v : Velocity) : MacroMoments := fun i => macroObservable i v

private abbrev Chart := ℝ × Velocity

private def liftVelocity (v : Velocity) : Chart :=
  ((bracket v)⁻¹, (bracket v)⁻¹ • v)

private def liftDerivative (p : Chart × Velocity) : Chart :=
  let z := p.1
  let u := p.2
  let a := ⟪z.2, u⟫_ℝ
  (-z.1 ^ 2 * a, z.1 • u - (z.1 * a) • z.2)

private theorem smooth_liftVelocity : ContDiff ℝ ∞ liftVelocity := by
  have hb : ContDiff ℝ ∞ bracket :=
    (contDiff_const.add (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).sqrt
      (fun v => by dsimp; positivity)
  have hi := hb.inv (fun v => (bracket_pos v).ne')
  exact hi.prodMk (hi.smul contDiff_id)

private theorem smooth_liftDerivative : ContDiff ℝ ∞ liftDerivative := by
  have hi : ContDiff ℝ ∞ (fun p : Chart × Velocity => ⟪p.1.2, p.2⟫_ℝ) :=
    (contDiff_snd.comp contDiff_fst).inner ℝ contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : Chart × Velocity => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : Chart × Velocity => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  exact ((hx.pow 2).neg.mul hi).prodMk
    ((hx.smul contDiff_snd).sub ((hx.mul hi).smul hy))

private theorem fderiv_liftVelocity (v u : Velocity) :
    fderiv ℝ liftVelocity v u = liftDerivative (liftVelocity v, u) := by
  have hv := hasFDerivAt_id (𝕜 := ℝ) (x := v)
  have hb : HasFDerivAt bracket _ v := (hv.norm_sq.const_add 1).sqrt (by dsimp; positivity)
  have hi := (hasDerivAt_inv (bracket_pos v).ne').comp_hasFDerivAt v hb
  have he : HasFDerivAt liftVelocity _ v := hi.prodMk (hi.smul hv)
  rw [he.fderiv]
  have hp := bracket_pos v
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply,
    liftDerivative, liftVelocity, real_inner_smul_left, Function.comp_apply,
    id_eq, two_smul, show √(1 + ‖v‖ ^ 2) = bracket v from rfl]
  apply Prod.ext
  · dsimp
    field_simp
    ring
  · dsimp
    module

private theorem norm_liftVelocity (v : Velocity) : ‖liftVelocity v‖ ≤ 1 := by
  have hp := bracket_pos v
  rw [liftVelocity, Prod.norm_mk, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact max_le (inv_le_one_of_one_le₀ (bracket_ge_one v))
    ((inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact norm_le_bracket _))

private def momentPolynomial (z : Chart) : MacroMoments
  | .inl _ => z.1 ^ 3
  | .inr (.inl i) => z.1 ^ 2 * z.2 i
  | .inr (.inr (i,j)) => z.1 * z.2 i * z.2 j

private theorem smooth_momentPolynomial : ContDiff ℝ ∞ momentPolynomial := by
  refine contDiff_pi.mpr fun i => ?_
  have hj (k : Fin 3) : ContDiff ℝ ∞ (fun z : Chart => z.2 k) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ => ℝ) k).contDiff.comp contDiff_snd
  rcases i with _ | i | ⟨i,j⟩
  · exact contDiff_fst.pow 3
  · exact (contDiff_fst.pow 2).mul (hj i)
  · exact (contDiff_fst.mul (hj i)).mul (hj j)

private theorem momentMap_eq : momentMap = momentPolynomial ∘ liftVelocity := by
  funext v i
  rcases i with _ | i | ⟨i,j⟩ <;>
    simp only [momentMap, macroObservable, weight, Function.comp_apply,
      momentPolynomial, liftVelocity, PiLp.smul_apply, smul_eq_mul, inv_pow] <;> ring

theorem smooth_momentMap : ContDiff ℝ ∞ momentMap := by
  rw [momentMap_eq]
  exact smooth_momentPolynomial.comp smooth_liftVelocity


private theorem lift_mem (v u : Velocity) (hu : ‖u‖ = 1) :
    (liftVelocity v, u) ∈ closedBall (0 : Chart × Velocity) 1 := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_mk, hu]
  exact max_le (norm_liftVelocity v) le_rfl

private theorem derivative_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Velocity → E} {G : Chart × Velocity → E} (hc : Continuous G)
    (he : ∀ v u, fderiv ℝ X v u = G (liftVelocity v, u)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ‖fderiv ℝ X v‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Chart × Velocity) 1).exists_bound_of_continuousOn
    hc.continuousOn
  have hp := (norm_nonneg _).trans (hB 0 (mem_closedBall_self zero_le_one))
  refine ⟨B, hp, fun v => ContinuousLinearMap.opNorm_le_of_unit_norm hp ?_⟩
  intro u hu
  rw [he]
  exact hB _ (lift_mem v u hu)

private def momentDerivative (p : Chart × Velocity) :=
  fderiv ℝ momentPolynomial p.1 (liftDerivative p)

private theorem smooth_momentDerivative : ContDiff ℝ 1 momentDerivative := by
  have hd : ContDiff ℝ 1 (fderiv ℝ momentPolynomial) :=
    (smooth_momentPolynomial.fderiv_right (m := ∞) (by simp)).of_le (by simp)
  exact (hd.comp contDiff_fst).clm_apply (smooth_liftDerivative.of_le (by simp))

private theorem fderiv_momentMap (v u : Velocity) :
    fderiv ℝ momentMap v u = momentDerivative (liftVelocity v, u) := by
  rw [momentMap_eq, fderiv_comp _ (smooth_momentPolynomial.differentiable (by simp) _)
    (smooth_liftVelocity.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    fderiv_liftVelocity]
  rfl

/-- The derivative of the vector of macroscopic quantities is bounded and
Lipschitz. Both bounds are needed for the singular Coulomb kernel. -/
theorem momentMap_derivative_difference :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v w : Velocity,
      ‖fderiv ℝ momentMap v - fderiv ℝ momentMap w‖ ≤ B * min ‖v - w‖ 1 := by
  obtain ⟨L, hL, hl⟩ := derivative_bound smooth_liftDerivative.continuous fderiv_liftVelocity
  obtain ⟨A, hA, ha⟩ := derivative_bound smooth_momentDerivative.continuous fderiv_momentMap
  obtain ⟨D, hd⟩ := (isCompact_closedBall (0 : Chart × Velocity) 1).exists_bound_of_continuousOn
    (smooth_momentDerivative.continuous_fderiv le_rfl).continuousOn
  have hD := (norm_nonneg _).trans (hd 0 (mem_closedBall_self zero_le_one))
  have hp : 0 ≤ 2 * A + D * L := by positivity
  refine ⟨_, hp, fun v w => ?_⟩
  rcases le_total ‖v - w‖ 1 with hnear | hfar
  · rw [min_eq_left hnear]
    have hdist := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun v _ => smooth_liftVelocity.differentiable (by simp) v) (fun x _ => hl x)
      (mem_univ w) (mem_univ v)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro u hu
    rw [ContinuousLinearMap.sub_apply, fderiv_momentMap, fderiv_momentMap]
    have h := (convex_closedBall (0 : Chart × Velocity) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => smooth_momentDerivative.differentiable le_rfl z) hd
      (lift_mem w u hu) (lift_mem v u hu)
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h
    linarith only [h, mul_le_mul_of_nonneg_left hdist hD, mul_nonneg hA (norm_nonneg (v - w))]
  · rw [min_eq_right hfar, mul_one]
    exact (norm_sub_le _ _).trans (by linarith only [ha v, ha w, mul_nonneg hD hL])

end FengWangKac
