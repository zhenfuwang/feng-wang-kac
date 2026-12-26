import FengWangKac.GaussianPoincareMoment

/-!
# Rotation of two independent Maxwellian velocities

The rotation preserves the sum of squared norms. To check preservation
of six-dimensional Lebesgue measure, test the linear change of variables
against the invariant Gaussian product density of mass one.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.GaussianRotation

abbrev Pair := Velocity × Velocity

def turn (t : ℝ) (z : Pair) : Pair :=
  (cos t • z.1 + sin t • z.2, -sin t • z.1 + cos t • z.2)

theorem continuous_turn : Continuous (Function.uncurry turn) := by
  unfold Function.uncurry turn
  fun_prop

theorem energy (t : ℝ) (z : Pair) :
    ‖(turn t z).1‖ ^ 2 + ‖(turn t z).2‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  simp only [turn, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) * Real.sin_sq_add_cos_sq t

theorem density (t : ℝ) (z : Pair) :
    maxwellian (turn t z).1 * maxwellian (turn t z).2 = maxwellian z.1 * maxwellian z.2 := by
  unfold maxwellian
  rw [mul_mul_mul_comm, mul_mul_mul_comm maxwellianScale⁻¹ _ maxwellianScale⁻¹,
    ← exp_add, ← exp_add, ← mul_add, energy, mul_add]

private def turnLinear (t : ℝ) : Pair →ₗ[ℝ] Pair where
  toFun := turn t
  map_add' x y := by
    apply Prod.ext <;> simp only [turn, Prod.fst_add, Prod.snd_add] <;> module
  map_smul' a x := by
    apply Prod.ext <;> simp only [turn, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

private theorem det_ne (t : ℝ) : LinearMap.det (turnLinear t) ≠ 0 := by
  intro hz
  refine (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (eq_bot_iff.mpr ?_)
  intro z hz
  have he := energy t z
  change turn t z = 0 at hz
  rw [hz] at he
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at he
  have h₁ : ‖z.1‖ = 0 := by nlinarith [sq_nonneg ‖z.2‖]
  have h₂ : ‖z.2‖ = 0 := by nlinarith [sq_nonneg ‖z.1‖]
  exact show z = 0 from Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)

theorem preserving (t : ℝ) :
    MeasurePreserving (turn t) (volume.prod volume) (volume.prod volume) := by
  let μ : Measure Pair := volume.prod volume
  let D (z : Pair) := maxwellian z.1 * maxwellian z.2
  have hc : Continuous D :=
    (continuous_maxwellian.comp continuous_fst).mul (continuous_maxwellian.comp continuous_snd)
  have ht : Measurable (turn t) := (turnLinear t).continuous_of_finiteDimensional.measurable
  let d := |(LinearMap.det (turnLinear t))⁻¹|
  have hm : Measure.map (turn t) μ = ENNReal.ofReal d • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ (det_ne t)
  have hD : (∫ z, D z ∂μ) = 1 := by
    unfold μ D
    rw [integral_prod_mul, integral_maxwellian, one_mul]
  have h : (∫ z, D z ∂Measure.map (turn t) μ) = 1 := by
    rw [integral_map ht.aemeasurable hc.aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ (density t))).trans hD
  rw [hm, integral_smul_measure, hD, smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _)] at h
  change d = 1 at h
  exact ⟨ht, hm.trans (by rw [h, ENNReal.ofReal_one, one_smul])⟩

/-- The first component goes from x to y over a quarter turn and the
second component is exactly its derivative. -/
theorem derivative (t : ℝ) (z : Pair) :
    HasDerivAt (fun s => (turn s z).1) (turn t z).2 t :=
  ((Real.hasDerivAt_cos t).smul_const z.1).add ((Real.hasDerivAt_sin t).smul_const z.2)

end FengWangKac.GaussianRotation
