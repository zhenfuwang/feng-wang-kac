import FengWangKac.BarrierLandau
import FengWangKac.FluxSplit

/-!
# Upper bound for the Landau coefficient in Lemma 2.1

A spare Gaussian factor pays for the velocity weight. Near the collision
diagonal the translated inverse square is locally integrable in dimension
three. This gives both inverse distance estimates with a common envelope
whose integral is independent of the observation velocity.
-/

noncomputable section
open MeasureTheory Real Metric Set
open scoped InnerProductSpace

namespace FengWangKac

variable {a K A α : ℝ} {f : Velocity → ℝ}

private theorem gaussian_le_sq_dist_envelope (ha : 0 < a) {v w : Velocity} (hne : v ≠ w) :
    exp (-a * ‖w‖ ^ 2) ≤ ‖v - w‖ ^ 2 * fluxEnvelope a v w := by
  rcases le_total ‖v - w‖ 1 with hd | hd
  · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hs : v - w ∈ closedBall (0 : Velocity) 1 := by simpa using hd
    rw [fluxEnvelope, fluxSingularity, indicator_of_mem hs, mul_add,
      mul_inv_cancel₀ (by positivity : ‖v - w‖ ^ 2 ≠ 0)]
    exact (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))).trans
      (le_add_of_nonneg_left (by positivity))
  · exact (gaussian_le_fluxEnvelope a v w).trans
      (le_mul_of_one_le_left (fluxEnvelope_nonneg a v w) (one_le_pow₀ hd))

/-- The translated majorant controls both singularities, with one or two
powers of decay in the observation velocity. -/
theorem FluxWeight.inverse_distance_bounds (h : FluxWeight f K a) (v : Velocity) :
    ∀ᵐ w ∂volume, ‖f w‖ / ‖v - w‖ ≤ 2 * K / bracket v * fluxEnvelope a v w ∧
      ‖f w‖ / ‖v - w‖ ^ 2 ≤ 4 * K / bracket v ^ 2 * fluxEnvelope a v w := by
  have hK := h.nonneg
  have hv := bracket_pos v
  filter_upwards [h.bound, ae_velocity_ne v] with w hw hne
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he := fluxEnvelope_nonneg a v w
  have hg := gaussian_le_fluxEnvelope a v w
  have hg₂ := gaussian_le_sq_dist_envelope h.pos hne
  have hg₁ : exp (-a * ‖w‖ ^ 2) ≤ ‖v - w‖ * fluxEnvelope a v w := by
    rcases le_total ‖v - w‖ 1 with hs | hs
    · exact hg₂.trans (mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_of_le_one_right hd.le hs) he)
    · exact hg.trans (le_mul_of_one_le_left he hs)
  have hq := bracket_ge_one w
  have hq₂ := one_le_pow₀ (n := 2) hq
  have hz := bracket_le_dist_add v w
  have h₁ : bracket v ≤ bracket w ^ 2 * (1 + ‖v - w‖) := by
    linarith only [hz, mul_le_mul_of_nonneg_right hq₂ hd.le,
      le_mul_of_one_le_right (bracket_pos w).le hq]
  have h₂ : bracket v ^ 2 ≤ 2 * bracket w ^ 2 * (1 + ‖v - w‖ ^ 2) := by
    linarith only [pow_le_pow_left₀ hv.le hz 2, sq_nonneg (‖v - w‖ - bracket w),
      mul_le_mul_of_nonneg_right hq₂ (sq_nonneg ‖v - w‖)]
  constructor
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hv]
    calc
      _ ≤ ‖f w‖ * (bracket w ^ 2 * (1 + ‖v - w‖)) :=
        mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
      _ ≤ K * exp (-a * ‖w‖ ^ 2) * (1 + ‖v - w‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hg₁ hK,
          mul_le_mul_of_nonneg_left hg (mul_nonneg hK hd.le)]
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ ‖f w‖ * (2 * bracket w ^ 2 * (1 + ‖v - w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
      _ ≤ K * exp (-a * ‖w‖ ^ 2) * (2 * (1 + ‖v - w‖ ^ 2)) := by
        linarith only [mul_le_mul_of_nonneg_right hw
          (by positivity : 0 ≤ 2 * (1 + ‖v - w‖ ^ 2))]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hg₂ hK,
          mul_le_mul_of_nonneg_left hg (mul_nonneg hK (sq_nonneg ‖v - w‖))]

private theorem coulomb_quadratic_le (z p : Velocity) :
    ⟪p, coulomb z p⟫_ℝ ≤ ‖p‖ ^ 2 / ‖z‖ := by
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _)

theorem FluxWeight.landau_majorant (h : FluxWeight f K a) (v p : Velocity) :
    ∀ᵐ w ∂volume, ‖⟪p, coulomb (v - w) p⟫_ℝ * f w‖ ≤
      (2 * K / bracket v * ‖p‖ ^ 2) * fluxEnvelope a v w := by
  filter_upwards [h.inverse_distance_bounds v] with w hw
  rw [norm_mul, Real.norm_of_nonneg (coulomb_nonneg _ _)]
  refine (mul_le_mul_of_nonneg_right (coulomb_quadratic_le _ _) (norm_nonneg _)).trans ?_
  convert mul_le_mul_of_nonneg_left hw.1 (sq_nonneg ‖p‖) using 1 <;> ring

/-- Integrability for measurable data, without a nonnegativity assumption. -/
theorem FluxWeight.landau_integrable (h : FluxWeight f K a) (v p : Velocity) :
    Integrable (fun w => ⟪p, coulomb (v - w) p⟫_ℝ * f w) := by
  have hz : Continuous (fun w : Velocity => v - w) := continuous_const.sub continuous_id
  have hm : Measurable (fun w => ⟪p, coulomb (v - w) p⟫_ℝ) := by
    simp only [coulomb_quadratic, cross_norm_sq]
    exact ((hz.norm.measurable.pow_const 2).mul_const _ |>.sub
      ((hz.inner (𝕜 := ℝ) continuous_const).measurable.pow_const 2)).div
        (hz.norm.measurable.pow_const 3)
  exact ((fluxEnvelope_integrable h.pos v).const_mul _).mono'
    (hm.aestronglyMeasurable.mul h.measurable) (h.landau_majorant v p)

/-- The coefficient estimate for a measurable, possibly signed density. -/
theorem FluxWeight.landau_upper (h : FluxWeight f K a) (v p : Velocity) :
    |landauQuadratic f v p| ≤ 2 * K * fluxEnvelopeMass a / bracket v * ‖p‖ ^ 2 := by
  rw [← Real.norm_eq_abs, landauQuadratic]
  refine (norm_integral_le_of_norm_le ((fluxEnvelope_integrable h.pos v).const_mul _)
    (h.landau_majorant v p)).trans_eq ?_
  rw [integral_const_mul, integral_fluxEnvelope h.pos]
  ring

/-- Lemma 2.1(3), coefficient estimate. The Gaussian upper bound alone
suffices for nonnegative densities, uniformly in the directions v and p. -/
theorem landau_upper (A α : ℝ) (hA : 0 < A) (hα : 0 < α) :
    ∃ C > (0 : ℝ), ∀ f : Velocity → ℝ, (∀ v, 0 ≤ f v) →
      (∀ᵐ v ∂volume, f v ≤ A * exp (-α * ‖v‖ ^ 2)) →
      ∀ v p, landauQuadratic f v p ≤ C / bracket v * ‖p‖ ^ 2 := by
  let g (w : Velocity) := A * exp (-α * ‖w‖ ^ 2)
  have ha : 0 < α / 3 := by positivity
  have hg : FluxWeight g (A * exp (α / 3) / (α / 3)) (2 * (α / 3)) := by
    refine FluxWeight.of_gaussian ((gaussian_integrable_velocity hα).const_mul A).aestronglyMeasurable
      hA.le ha ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (by unfold g; positivity : 0 ≤ g v),
      show 3 * (α / 3) = α by ring]
  have hp := fluxEnvelopeMass_nonneg hg.pos
  refine ⟨2 * (A * exp (α / 3) / (α / 3)) * fluxEnvelopeMass (2 * (α / 3)) + 1,
    by positivity, ?_⟩
  intro f hf hu v p
  have hle : landauQuadratic f v p ≤ landauQuadratic g v p := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w =>
      mul_nonneg (coulomb_nonneg _ _) (hf w)) (hg.landau_integrable v p) ?_
    exact hu.mono fun w hw => mul_le_mul_of_nonneg_left hw (coulomb_nonneg _ _)
  exact (hle.trans ((le_abs_self _).trans (hg.landau_upper v p))).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (bracket_pos v).le) (sq_nonneg _))

end FengWangKac
