import FengWangKac.CoulombTrace

/-!
# Distributional Coulomb source for a density without derivative estimates

The derivative falls on the compactly supported test. Absolute
integrability on the product space follows from the translated Coulomb
majorant. After interchanging variables the radial integral is the
point source applied to the test.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f g : Velocity → ℝ} {K a : ℝ}

namespace WeakMass

abbrev axis (i : Fin 3) : Velocity := EuclideanSpace.single i 1

/-- The pairing of the Coulomb drift with the test gradient. -/
def drift (f g : Velocity → ℝ) (v : Velocity) :=
  ∑ i, fderiv ℝ g v (axis i) * coulombMoment f v (axis i)

private def kernel (f g : Velocity → ℝ) (v w : Velocity) :=
  f w * (fderiv ℝ g v (w - v) / ‖w - v‖ ^ 3)

private theorem kernel_bound (hw : FluxWeight f K a) (g : Velocity → ℝ) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖kernel f g v w‖ ≤
      (‖fderiv ℝ g v‖ * (4 * K)) * fluxEnvelope a v w := by
  filter_upwards [hw.inverse_distance_bounds v, ae_velocity_ne v] with w h hne
  have hd := norm_sub_pos_iff.mpr hne
  have hk := hw.nonneg
  have hi : ‖f w‖ / ‖v - w‖ ^ 2 ≤ 4 * K * fluxEnvelope a v w :=
    h.2.trans (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (one_le_pow₀ (bracket_ge_one _))) (fluxEnvelope_nonneg _ _ _))
  rw [kernel, norm_mul, norm_div, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((fderiv ℝ g v).le_opNorm _) (by positivity)) (norm_nonneg _)).trans ?_
  rw [norm_sub_rev w v, mul_assoc ‖fderiv ℝ g v‖ (4 * K)]
  convert mul_le_mul_of_nonneg_left hi (norm_nonneg (fderiv ℝ g v)) using 1
  field_simp

private theorem kernel_integrable (hw : FluxWeight f K a) (hf : Continuous f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (Function.uncurry (kernel f g)) (volume.prod volume) := by
  let Z := Function.uncurry (kernel f g)
  have hD := hg.continuous_fderiv le_rfl
  have hm : Measurable Z := by
    unfold Z Function.uncurry kernel
    have ha := (hD.comp (continuous_fst (Y := Velocity))).clm_apply
      (continuous_snd.sub continuous_fst)
    exact (hf.measurable.comp measurable_snd).mul
      (ha.measurable.div ((continuous_snd.sub continuous_fst).norm.pow 3).measurable)
  have hi (v) := (fluxEnvelope_integrable hw.pos v).const_mul (‖fderiv ℝ g v‖ * (4 * K))
  have hz (v) : Integrable (kernel f g v) := (hi v).mono'
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (kernel_bound hw g v)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hz,?_⟩
  have hd : Integrable (fderiv ℝ g) := hD.integrable_of_hasCompactSupport (hc.fderiv ℝ)
  refine ((hd.norm.mul_const (4 * K)).mul_const (fluxEnvelopeMass a)).mono'
    hm.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (integral_mono_ae (hz v).norm (hi v) (kernel_bound hw g v)).trans_eq
    (by rw [integral_const_mul, integral_fluxEnvelope hw.pos])

private theorem compact_weight (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ C : ℝ, FluxWeight g C 1 := by
  let h (v : Velocity) := g v * (bracket v ^ 2 * exp (‖v‖ ^ 2))
  have h₁ : Continuous h := by unfold h bracket; fun_prop
  have h₂ : HasCompactSupport h := hc.mul_right
  obtain ⟨C,hC⟩ := h₂.exists_bound_of_continuous h₁
  refine ⟨C,hg.aestronglyMeasurable,(norm_nonneg _).trans (hC 0),zero_lt_one,?_⟩
  filter_upwards with v
  have hb := hC v
  unfold h at hb
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le),
    ← mul_assoc] at hb
  rw [neg_one_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact hb

private theorem kernel_first (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (f : Velocity → ℝ)
    (w : Velocity) (hi : Integrable (fun v => kernel f g v w)) :
    (∫ v, kernel f g v w) = f w * (4 * π * g w) := by
  obtain ⟨C,hC⟩ := compact_weight hg.continuous hc
  by_cases hw : f w = 0
  · simp [kernel, hw]
  have h := (integrable_comp_sub_left _ w).mpr hi
  simp only [kernel, sub_sub_cancel] at h
  have hz := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hw) _).mp h
  rw [← integral_sub_left_eq_self _ volume w]
  simp only [kernel, sub_sub_cancel, integral_const_mul]
  rw [hC.coulomb_radial_integral (hg.differentiable le_rfl) w hz]

private theorem expand (L : Velocity →L[ℝ] ℝ) (z : Velocity) :
    (∑ i, L (axis i) * coulombScalar (axis i) z) = L z / ‖z‖ ^ 3 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he (i : Fin 3) : e i = axis i := EuclideanSpace.basisFun_apply _ _ _
  have hs := congrArg L (e.sum_repr' z)
  simp only [map_sum, map_smul, smul_eq_mul] at hs
  have hm (i : Fin 3) : L (e i) * ⟪z,e i⟫_ℝ = ⟪e i,z⟫_ℝ * L (e i) := by
    rw [mul_comm, real_inner_comm]
  simp only [← he, coulombScalar, ← mul_div_assoc, ← Finset.sum_div, hm, hs]

private theorem kernel_second (hw : FluxWeight f K a) (g : Velocity → ℝ) (v : Velocity) :
    (∫ w, kernel f g v w) = -drift f g v := by
  have hi (i) := (hw.moment_integrable v (axis i)).const_mul (fderiv ℝ g v (axis i))
  simp only [drift, coulombMoment, ← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => hi i), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [← mul_assoc, ← Finset.sum_mul, expand, kernel]
  rw [← neg_sub v w, map_neg, norm_neg]
  ring

end WeakMass

open WeakMass

/-- Weak divergence of the convolved Coulomb field, with no hypothesis
on decay of any spatial derivative of the density. -/
theorem FluxWeight.coulomb_weak_trace (hw : FluxWeight f K a) (hf : Continuous f)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    Integrable (drift f g) ∧ (∫ v, drift f g v) = -4 * π * ∫ v, f v * g v := by
  have hi := kernel_integrable hw hf hg hc
  have hd : Integrable (drift f g) := by
    refine hi.integral_prod_left.neg.congr (ae_of_all _ fun v => ?_)
    change -(∫ w, kernel f g v w) = _
    rw [kernel_second hw, neg_neg]
  have he := integral_integral_swap hi
  rw [integral_congr_ae (ae_of_all _ (kernel_second hw g)), integral_neg] at he
  have h₁ : (∫ w, ∫ v, kernel f g v w) = 4 * π * ∫ w, f w * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hi.prod_left_ae] with w h
    rw [kernel_first hg hc f w h]
    ring
  exact ⟨hd, by linarith only [he,h₁]⟩

end FengWangKac
