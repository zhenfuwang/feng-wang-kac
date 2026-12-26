import FengWangKac.MomentNearBasic
import FengWangKac.MomentGrowthGaussian
import FengWangKac.FluxRewriteMean

/-!
# An integrable majorant for moment tests on the product

A single inverse square suffices for the directed action, either
fixed-partner trace and the score. Its product with the second density
has uniformly bounded mass by the translated Gaussian envelope.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac.MomentGrowth

def dominant (z : Velocity) := 1 + (‖z‖ ^ 2)⁻¹

theorem dominant_one (z : Velocity) : 1 ≤ dominant z :=
  le_add_of_nonneg_right (by positivity)

theorem dominant_pos (z : Velocity) : 0 < dominant z := zero_lt_one.trans_le (dominant_one _)

theorem dominant_inv (z : Velocity) : ‖z‖⁻¹ ≤ dominant z := by
  rw [dominant,← inv_pow]
  linarith only [sq_nonneg (‖z‖⁻¹ - 1/2)]

theorem dominant_drift (v z : Velocity) : |coulombScalar v z| ≤ bracket v * dominant z := by
  by_cases hz : z = 0
  · rw [hz,coulombScalar,inner_zero_left,zero_div,abs_zero]
    exact mul_nonneg (bracket_pos _).le (dominant_pos _).le
  have hp := norm_pos_iff.mpr hz
  rw [coulombScalar,abs_div,abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 3)]
  refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul (norm_le_bracket v)
    (le_add_of_nonneg_left zero_le_one : (‖z‖ ^ 2)⁻¹ ≤ dominant z)
      (by positivity) (bracket_pos v).le)
  exact le_of_eq (by field_simp)

theorem dominant_coulomb (v z p : Velocity) :
    |⟪v,coulomb z p⟫_ℝ| ≤ bracket v * (‖p‖ * ‖z‖⁻¹) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [← div_eq_mul_inv]
  exact mul_le_mul (norm_le_bracket v) (norm_coulomb_le _ _) (norm_nonneg _) (bracket_pos v).le

variable {K a l L : ℝ} {f : Velocity → ℝ}

private theorem dominant_weight (h : FluxWeight f K a) (v : Velocity) :
    ∀ᵐ w ∂volume, dominant (v-w) * ‖f w‖ ≤ (5 * K) * fluxEnvelope a v w := by
  have hK := h.nonneg
  filter_upwards [h.bound,h.inverse_distance_bounds v] with w hw hh
  have h₁ := (le_mul_of_one_le_right (norm_nonneg (f w))
    (one_le_pow₀ (bracket_ge_one w) (n := 2))).trans
      (hw.trans (mul_le_mul_of_nonneg_left (gaussian_le_fluxEnvelope a v w) hK))
  have h₂ := hh.2.trans (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) (one_le_pow₀ (bracket_ge_one v))) (fluxEnvelope_nonneg _ _ _))
  rw [dominant,add_mul,one_mul,inv_mul_eq_div]
  linarith only [h₁,h₂]

theorem near_integrable (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : Continuous f) {g : Velocity → Velocity → ℝ} (hm : Measurable (Function.uncurry g))
    {B : ℝ} (hB : 0 ≤ B) (m : ℕ)
    (hb : ∀ v w, |g v w| ≤ B * bracket v ^ m * dominant (v-w)) :
    Integrable (weighted f g) (volume.prod volume) := by
  have hw := hf.fluxWeight hl hL
  let K := L * exp (l/3) / (l/3)
  let a := 2 * (l/3)
  have ha : 0 < a := hw.pos
  have hK : 0 ≤ K := hw.nonneg
  have hi : Integrable (fun v => bracket v ^ m * f v) := by
    refine (gaussian_power m L hl).mono'
      ((power_smooth m).continuous.mul hc).aestronglyMeasurable ?_
    filter_upwards [hf.upper] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (pow_pos (bracket_pos v) _).le (hf.pos v).le)]
    exact mul_le_mul_of_nonneg_left hv (pow_pos (bracket_pos _) _).le
  have hm' : Measurable (weighted f g) :=
    (hc.measurable.comp measurable_fst).mul (hm.mul (hc.measurable.comp measurable_snd))
  let D (v : Velocity) := (bracket v ^ m * f v) * (B * (5*K))
  have hx (v : Velocity) : ∀ᵐ w ∂volume,
      ‖weighted f g (v,w)‖ ≤ D v * fluxEnvelope a v w := by
    filter_upwards [dominant_weight hw v] with w h
    have hp := bracket_pos v
    have hp' := hf.pos v
    rw [weighted,norm_mul,norm_mul,Real.norm_of_nonneg hp'.le,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hb v w) (norm_nonneg _)) hp'.le).trans ?_
    rw [mul_assoc (B * _)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) hp'.le).trans_eq ?_
    unfold D K a
    ring
  have hz (v) : Integrable (fun w => weighted f g (v,w)) :=
    ((fluxEnvelope_integrable ha v).const_mul (D v)).mono'
      (hm'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hx v)
  refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨ae_of_all _ hz,?_⟩
  refine ((hi.mul_const (B * (5*K))).mul_const (fluxEnvelopeMass a)).mono'
    hm'.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono_ae (hz v).norm ((fluxEnvelope_integrable ha v).const_mul (D v))
    (hx v)).trans_eq ?_
  rw [integral_const_mul,integral_fluxEnvelope ha]

end FengWangKac.MomentGrowth
