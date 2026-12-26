import FengWangKac.LandauEntropyFlux

/-!
# Collision invariants of the classical Landau equation

For a scalar moment, the two-particle flux pairing vanishes when the
gradients at v and w agree on vectors perpendicular to v-w. This covers
all linear moments and the squared speed. Gaussian moments give absolute
integrability before the two particles are interchanged.
-/

noncomputable section

open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

/-- A collision invariant with quadratic growth of the test and its gradient. -/
structure LandauMoment (ψ : Velocity → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  diff : Differentiable ℝ ψ
  regular : Continuous (gradient ψ)
  growth : ∀ v, ‖ψ v‖ ≤ B * bracket v ^ 2
  slope : ∀ v, ‖gradient ψ v‖ ≤ B * bracket v ^ 2
  invariant : ∀ v w z : Velocity, ⟪v - w,z⟫_ℝ = 0 →
    ⟪gradient ψ v,z⟫_ℝ = ⟪gradient ψ w,z⟫_ℝ

namespace LandauMoment

variable {f ψ : Velocity → ℝ} {B G H c M : ℝ}

private theorem norm_le_sq (v : Velocity) : ‖v‖ ≤ bracket v ^ 2 :=
  (norm_le_bracket _).trans (le_self_pow₀ (bracket_ge_one _) (by decide))

/-- Every linear functional, including the three components of momentum. -/
theorem linear (p : Velocity) : LandauMoment (fun v => ⟪p,v⟫_ℝ) ‖p‖ := by
  have hg : gradient (fun v => ⟪p,v⟫_ℝ) = fun _ => p := by
    funext v
    apply ext_inner_right ℝ
    intro w
    change ⟪gradient (innerSL ℝ p) v,w⟫_ℝ = _
    rw [gradient,toDual_symm_apply,(innerSL ℝ p).hasFDerivAt.fderiv]
    rfl
  refine ⟨norm_nonneg _,(innerSL ℝ p).differentiable,by rw [hg]; exact continuous_const,?_,?_,?_⟩
  · intro v
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_sq _) (norm_nonneg _))
  · intro v
    rw [hg]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (bracket_ge_one _))
  · intro v w z _
    rw [hg]

/-- The energy invariant follows from radial cancellation of the Coulomb matrix. -/
theorem kinetic : LandauMoment (fun v => ‖v‖ ^ 2) 2 := by
  have hg : gradient (fun v : Velocity => ‖v‖ ^ 2) = fun v => (2 : ℝ) • v := by
    funext v
    apply ext_inner_right ℝ
    intro w
    rw [gradient,toDual_symm_apply,(hasStrictFDerivAt_norm_sq v).hasFDerivAt.fderiv,
      real_inner_smul_left]
    simp [two_smul,two_mul]
  refine ⟨by norm_num, fun v => (hasStrictFDerivAt_norm_sq v).hasFDerivAt.differentiableAt,
    by rw [hg]; exact continuous_const.smul continuous_id,?_,?_,?_⟩
  · intro v
    rw [Real.norm_of_nonneg (sq_nonneg _),bracket_sq]
    linarith [sq_nonneg ‖v‖]
  · intro v
    rw [hg,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (norm_le_sq _) (by norm_num)
  · intro v w z hz
    rw [inner_sub_left,sub_eq_zero] at hz
    rw [hg,real_inner_smul_left,real_inner_smul_left,hz]

private def pair (ψ f : Velocity → ℝ) (p : Velocity × Velocity) :=
  ⟪gradient ψ p.1,collisionFlux f p.1 p.2⟫_ℝ * f p.1 * f p.2

private theorem integrable_pair (h : LandauMoment ψ B) (hf : FluxBounds f G H)
    (hd : Continuous f) (e : ExponentialEnergy f c M) :
    Integrable (pair ψ f) (volume.prod volume) := by
  have hm : Measurable (fun z : Velocity × Velocity =>
      ⟪gradient ψ z.1,collisionFlux f z.1 z.2⟫_ℝ) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ)).measurable.comp
      ((h.regular.measurable.comp measurable_fst).prodMk hf.measurable_collisionFlux_pair)
  have hi := e.second_moment.1.norm
  have hc := (hm.mul (hd.measurable.comp measurable_fst)).mul (hd.measurable.comp measurable_snd)
  refine ((hi.mul_prod hi).const_mul (B * (3 * G + 5 * H))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  have hB := h.nonneg
  have hb := (abs_real_inner_le_norm (gradient ψ p.1) (collisionFlux f p.1 p.2)).trans
    (mul_le_mul (h.slope _) (hf.flux_right p.1 p.2) (norm_nonneg _) (by positivity))
  simp only [pair,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  rw [Real.norm_eq_abs (⟪_,_⟫_ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg (f p.1)))
    (norm_nonneg (f p.2))).trans_eq ?_
  ring

/-- Fubini and antisymmetry of the Landau pair flux give zero moment production. -/
theorem pairing_zero (h : LandauMoment ψ B) (hf : FluxBounds f G H)
    (hd : Continuous f) (e : ExponentialEnergy f c M) :
    Integrable (fun v => ⟪gradient ψ v,landauMassFlux f v⟫_ℝ) ∧
      (∫ v, ⟪gradient ψ v,landauMassFlux f v⟫_ℝ) = 0 := by
  have hi := h.integrable_pair hf hd e
  have he (v : Velocity) :
      (∫ w, pair ψ f (v,w)) = ⟪gradient ψ v,landauMassFlux f v⟫_ℝ := by
    have hj : ⟪gradient ψ v,meanFlux f v⟫_ℝ =
        ∫ w, ⟪gradient ψ v,f w • collisionFlux f v w⟫_ℝ :=
      ((innerSL ℝ _).integral_comp_comm (hf.flux_integrable e.density_integrable v)).symm
    rw [landauMassFlux,real_inner_smul_right,hj,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [pair,real_inner_smul_right]
    ring
  refine ⟨hi.integral_prod_left.congr (ae_of_all _ he),?_⟩
  have hswap : (fun p : Velocity × Velocity => pair ψ f p.swap) = fun p => -pair ψ f p := by
    funext p
    rcases p with ⟨v,w⟩
    simp only [pair,Prod.swap_prod_mk]
    rw [collisionFlux_swap f v w,inner_neg_right,
      h.invariant _ _ _ (collisionFlux_orthogonal f v w)]
    ring
  have hz : (∫ p, pair ψ f p.swap ∂volume.prod volume) =
      ∫ p, pair ψ f p ∂volume.prod volume := integral_prod_swap _
  rw [hswap,integral_neg,integral_prod _ hi] at hz
  simp_rw [he] at hz
  linarith

end LandauMoment
end FengWangKac
