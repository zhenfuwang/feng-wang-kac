import FengWangKac.WeightedContinuumSlice

/-!
# Controlling the mixed moment by entropy production

Test the slice inequality with the mixed moment map itself. The
remaining cross term is nonnegative after integration. A lower
covariance bound then controls the operator norm of the map.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.Continuum

variable {f : Velocity → ℝ} {D c M : ℝ}

theorem sectionLoss_int (hI : Integrable (landauDissipationDensity f)) :
    Integrable (sectionLoss f) ∧
    (∫ w, sectionLoss f w) = 2 * landauEntropyDissipation f := by
  rw [Measure.volume_eq_prod] at hI
  refine ⟨hI.integral_prod_right, ?_⟩
  rw [landauEntropyDissipation, Measure.volume_eq_prod, integral_prod_symm _ hI]
  unfold sectionLoss
  ring

theorem linear_sq (T : Velocity →L[ℝ] Velocity) (w : Velocity) :
    ‖T w‖ ^ 2 ≤ ‖T‖ ^ 2 * bracket w ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm w).trans
    (mul_le_mul_of_nonneg_left (norm_le_bracket w) (norm_nonneg _))) 2

theorem Data.mixed_inequality (h : Data f (maxwellianScore f) D)
    (hz : Centered f (maxwellianScore f))
    (ha : (∫ v, angularMoment f (maxwellianScore f) v) = 0)
    (hi : Integrable (fun v => bracket v ^ 5 * f v))
    (hI : Integrable (landauDissipationDensity f))
    (hM : M = ∫ v, bracket v ^ 5 * f v) (hm : 1 ≤ M)
    (hc : ∀ T : Velocity →L[ℝ] Velocity, c * ‖T‖ ^ 2 ≤ ∫ w, ‖T w‖ ^ 2 * f w)
    {b : ℝ} (hb : 0 ≤ b) :
    let T := mixedMap f (maxwellianScore f)
    2 * b * (c * ‖T‖ ^ 2) ≤ 2 * landauEntropyDissipation f + 8*b^2*‖T‖^2*M^2 := by
  intro T
  obtain ⟨hl,he⟩ := sectionLoss_int hI
  have ht := (h.linear T).fisher_int
  have hk := hi.const_mul (8*b^2*‖T‖^2*M)
  have hi₁ := ((h.mixed_cross_int.add'' ht).const_mul (2*b))
  have hi₂ := hl.add'' hk
  have hu := integral_mono_ae hi₁ hi₂
  rw [integral_const_mul, integral_add h.mixed_cross_int ht, integral_add hl hk,
    integral_const_mul, ← hM, he] at hu
  refine le_trans (mul_le_mul_of_nonneg_left
    ((hc T).trans (le_add_of_nonneg_left h.mixed_cross_nonneg)) (by positivity : 0 ≤ 2*b))
    ((hu ?_).trans_eq (by ring))
  rw [Measure.volume_eq_prod] at hI
  filter_upwards [hI.prod_left_ae] with w hs
  have hp := h.probe_le hz ha hi hs (T w) b
  change 2*b*((_ + ⟪T w,T w⟫_ℝ)*f w) ≤ _ at hp
  rw [real_inner_self_eq_norm_sq, add_mul, ← hM] at hp
  refine hp.trans (add_le_add le_rfl ?_)
  have hw := h.pos w
  have hr := bracket_pos w
  have h' := mul_le_mul_of_nonneg_left (linear_sq T w)
    (by positivity : 0 ≤ 8*b^2*bracket w^3*f w*M)
  linarith only [h']

theorem Data.mixed_cost (h : Data f (maxwellianScore f) D)
    (hz : Centered f (maxwellianScore f))
    (ha : (∫ v, angularMoment f (maxwellianScore f) v) = 0)
    (hi : Integrable (fun v => bracket v ^ 5 * f v))
    (hI : Integrable (landauDissipationDensity f))
    (hM : M = ∫ v, bracket v ^ 5 * f v) (hm : 1 ≤ M)
    (hc₀ : 0 < c)
    (hc : ∀ T : Velocity →L[ℝ] Velocity, c * ‖T‖ ^ 2 ≤ ∫ w, ‖T w‖ ^ 2 * f w) :
    c^2 * ‖mixedMap f (maxwellianScore f)‖^2 ≤ 16*M^2*landauEntropyDissipation f := by
  have hu := h.mixed_inequality hz ha hi hI hM hm hc
    (by positivity : 0 ≤ c / (8*M^2))
  dsimp only at hu
  field_simp at hu
  linarith only [hu]

end FengWangKac.Continuum
