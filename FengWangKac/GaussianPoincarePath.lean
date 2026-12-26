import FengWangKac.GaussianPoincareRotation

/-!
# Comparing the values of a function along a Gaussian rotation

The fundamental theorem of calculus and Cauchy-Schwarz give a bound
by the integral of the squared directional derivative along the path.
The squared derivative is weighted by the unchanged product density.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Set
open scoped InnerProductSpace

namespace FengWangKac.GaussianRotation

private theorem integral_sq {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hc : Continuous F) :
    (∫ t in Ioc 0 T, F t) ^ 2 ≤ T * ∫ t in Ioc 0 T, F t ^ 2 := by
  let S := ∫ t in Ioc 0 T, F t
  have h₁ : IntegrableOn F (Ioc 0 T) := hc.integrableOn_Ioc
  have h₂ : IntegrableOn (fun t => F t ^ 2) (Ioc 0 T) := (hc.pow 2).integrableOn_Ioc
  have h₃ : IntegrableOn (fun _ => S ^ 2) (Ioc 0 T) := continuous_const.integrableOn_Ioc
  have hs : ∀ t, 2 * T * S * F t ≤ T ^ 2 * F t ^ 2 + S ^ 2 :=
    fun t => by nlinarith only [sq_nonneg (T * F t - S)]
  have h := integral_mono (h₁.integrable.const_mul (2 * T * S))
    ((h₂.integrable.const_mul (T ^ 2)).add h₃) hs
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (h₂.integrable.const_mul _) h₃, integral_const_mul,
    setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left hT.le, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hT
  unfold S at h
  linarith only [h]

def slope (g : Velocity → ℝ) (z : Pair) := ⟪gradient g z.1,z.2⟫_ℝ

def cost (g : Velocity → ℝ) (z : Pair) :=
  slope g z ^ 2 * (maxwellian z.1 * maxwellian z.2)

theorem cost_nonneg (g : Velocity → ℝ) (z : Pair) : 0 ≤ cost g z :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (maxwellian_pos _).le (maxwellian_pos _).le)

variable {g : Velocity → ℝ}

theorem continuous_slope (hg : ContDiff ℝ 1 g) : Continuous (slope g) := by
  have hc : Continuous (gradient g) :=
    (toDual ℝ Velocity).symm.continuous.comp (hg.continuous_fderiv le_rfl)
  exact (hc.comp continuous_fst).inner (𝕜 := ℝ) continuous_snd

theorem continuous_cost (hg : ContDiff ℝ 1 g) : Continuous (cost g) :=
  ((continuous_slope hg).pow 2).mul
    ((continuous_maxwellian.comp continuous_fst).mul (continuous_maxwellian.comp continuous_snd))

theorem path_bound (hg : ContDiff ℝ 1 g) (z : Pair) :
    (g z.1 - g z.2) ^ 2 * maxwellian z.1 * maxwellian z.2 ≤
      (π / 2) * ∫ t in Ioc 0 (π / 2), cost g (turn t z) := by
  have hturn : Continuous (fun t => turn t z) := by unfold turn; fun_prop
  have hc : Continuous (fun t => slope g (turn t z)) :=
    (continuous_slope hg).comp hturn
  have hd (t : ℝ) : HasDerivAt (fun s => g (turn s z).1) (slope g (turn t z)) t := by
    rw [slope, gradient, toDual_symm_apply]
    exact ((hg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t (derivative t z))
  have hp := half_pos Real.pi_pos
  have he : (∫ t in Ioc 0 (π / 2), slope g (turn t z)) = g z.2 - g z.1 := by
    rw [← intervalIntegral.integral_of_le hp.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    simp [turn]
  have h := integral_sq hp hc
  rw [he, sub_sq_comm] at h
  simp only [cost, density, integral_mul_const]
  rw [← mul_assoc (π / 2), mul_assoc _ (maxwellian z.1)]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg (maxwellian_pos _).le (maxwellian_pos _).le)

end FengWangKac.GaussianRotation
