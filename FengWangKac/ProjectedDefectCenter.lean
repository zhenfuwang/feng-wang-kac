import FengWangKac.ParallelFlux
import FengWangKac.LargeNumbersGaussian

/-!
# Centering the mean flux and its radial component

The two pair fields are skew under exchange of the velocities. The
second-moment estimate gives absolute integrability for Fubini.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

variable {f : Velocity → ℝ} {G H R c M : ℝ}

private theorem integral_skew {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : ExponentialEnergy f c M) (T : Velocity → Velocity → E)
    [MeasurableSpace E] [BorelSpace E] (hm : Measurable (Function.uncurry T))
    [SecondCountableTopology E]
    (hs : ∀ v w, T w v = -T v w) {B : ℝ}
    (hb : ∀ v w, ‖T v w‖ ≤ B * bracket w ^ 2) :
    (∫ v, f v • ∫ w, f w • T v w) = 0 := by
  let X (v w : Velocity) := (f v * f w) • T v w
  have i := e.density_integrable.mul_prod e.density_integrable
  have hi : Integrable (Function.uncurry X) (volume.prod volume) := by
    refine ((e.density_integrable.norm.mul_prod e.second_moment.1.norm).const_mul B).mono'
      (i.aestronglyMeasurable.smul hm.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖(f z.1 * f z.2) • T z.1 z.2‖ ≤ B * (‖f z.1‖ * ‖bracket z.2 ^ 2 * f z.2‖)
    rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hb z.1 z.2) (by positivity : 0 ≤ ‖f z.1‖ * ‖f z.2‖)).trans_eq
      (by ring)
  have hx : (∫ v, ∫ w, X v w) = -(∫ v, ∫ w, X v w) := by
    refine (integral_integral_swap hi).trans ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with v
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with w
    unfold X
    rw [hs v w, mul_comm, smul_neg]
  have hz : (2 : ℝ) • (∫ v, ∫ w, X v w) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hx
  simpa only [X, mul_smul, integral_smul] using (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem FluxBounds.smallMeanFlux_centered (h : FluxBounds f G H) (e : ExponentialEnergy f c M)
    (R : ℝ) : (∫ v, f v • smallMeanFlux f R v) = 0 :=
  integral_skew e (smallFlux f R) (h.measurable_smallFlux_pair R) (smallFlux_swap f R)
    (h.smallFlux_right R)

theorem FluxBounds.radialSmallMeanFlux_centered (h : FluxBounds f G H)
    (e : ExponentialEnergy f c M) (hR : 0 < R) :
    (∫ v, ⟪v, smallMeanFlux f R v⟫_ℝ * f v) = 0 := by
  let T := fun v w => ⟪v, smallFlux f R v w⟫_ℝ
  have hm : Measurable (Function.uncurry T) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1, z.2⟫_ℝ)).measurable.comp
        (measurable_fst.prodMk (h.measurable_smallFlux_pair R))
  have hs (v w : Velocity) : T w v = -T v w := by
    unfold T
    rw [smallFlux_swap f R v w, inner_neg_right, smallFlux_radial f R v w]
  have hb (v w : Velocity) : ‖T v w‖ ≤ 2 * R * (3 * G + 5 * H) * bracket w ^ 2 := by
    have := h.gradient_nonneg
    have := h.hessian_nonneg
    rcases le_total (2 * R) (bracket v) with hv | hv
    · simp only [T, smallFlux, fluxCutoff_zero hR hv, zero_mul, zero_smul,
        inner_zero_right, norm_zero]
      positivity
    rw [mul_assoc (2 * R)]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm v _).trans (mul_le_mul ((norm_le_bracket v).trans hv)
      (h.smallFlux_right R v w) (norm_nonneg _) (by positivity))
  refine Eq.trans (integral_congr_ae ?_) (integral_skew e T hm hs hb)
  filter_upwards with v
  have he : ⟪v, smallMeanFlux f R v⟫_ℝ = ∫ w, ⟪v, f w • smallFlux f R v w⟫_ℝ :=
    ((innerSL ℝ v).integral_comp_comm (h.smallFlux_integral_bound e R v).1).symm
  rw [he, mul_comm]
  simp only [T, real_inner_smul_right, smul_eq_mul]

end FengWangKac
