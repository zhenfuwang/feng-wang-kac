import FengWangKac.SharpGeometryAffine
import FengWangKac.EmpiricalLaw

/-!
# Centered weighted divergence of the four affine fields

The translation components are the weighted score. The dilation
component includes the divergence of the radial field.
-/

noncomputable section
open Real MeasureTheory
open scoped InnerProductSpace
namespace FengWangKac.Sharp

variable {f : Velocity → ℝ} {G H : ℝ}

def weightedDiv (f : Velocity → ℝ) (v : Velocity) : AffineMode :=
  WithLp.toLp 2 (weightScore f v,radialWeightScore f v)

theorem weightedDiv_inner (f : Velocity → ℝ) (v : Velocity) (q : AffineMode) :
    ⟪weightedDiv f v,q⟫_ℝ =
      ⟪weightScore f v,q.fst⟫_ℝ + radialWeightScore f v * q.snd := by
  simp [weightedDiv,WithLp.prod_inner_apply,RCLike.inner_apply,mul_comm]

theorem continuous_weightedDiv (h : FluxBounds f G H) : Continuous (weightedDiv f) :=
  (WithLp.prod_continuous_toLp 2 Velocity ℝ).comp
    (h.weightScore_continuous.prodMk h.radialWeightScore_continuous)

theorem measurable_weightedDiv (h : FluxBounds f G H) : Measurable (weightedDiv f) :=
  (continuous_weightedDiv h).measurable

theorem norm_weightedDiv (h : FluxBounds f G H) (v : Velocity) :
    ‖weightedDiv f v‖ ≤ 9 + 2*G := by
  have hg := h.gradient_nonneg
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖weightScore f v‖ ^ 2 + ‖radialWeightScore f v‖ ^ 2 ≤ _
  rw [Real.norm_eq_abs]
  nlinarith [h.weightScore_bound v,h.radialWeightScore_bound v,
    norm_nonneg (weightScore f v),abs_nonneg (radialWeightScore f v)]

theorem integrable_weightedDiv (h : FluxBounds f G H) (μ : Measure Velocity) [IsFiniteMeasure μ] :
    Integrable (weightedDiv f) μ :=
  (integrable_const (9 + 2*G)).mono' (measurable_weightedDiv h).aestronglyMeasurable
    (ae_of_all _ (norm_weightedDiv h))

theorem centered_weightedDiv (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hf : PositiveDensity f) :
    (∫ v, weightedDiv f v ∂(hf.law : Measure Velocity)) = 0 := by
  have hi := integrable_weightedDiv h (hf.law : Measure Velocity)
  apply modeCoordinates.injective
  apply Prod.ext
  · change translation (∫ v, weightedDiv f v ∂(hf.law : Measure Velocity)) = 0
    rw [← translation.integral_comp_comm hi]
    change (∫ v, weightScore f v ∂(hf.law : Measure Velocity)) = 0
    rw [PositiveDensity.law,ProbabilityMeasure.coe_mk,
      integral_withDensity_eq_integral_toReal_smul₀ hf.integrable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hf.pos _).le]
    exact h.weightScore_centered hd hf.pos hf.integrable
  · change dilation (∫ v, weightedDiv f v ∂(hf.law : Measure Velocity)) = 0
    rw [← dilation.integral_comp_comm hi]
    change (∫ v, radialWeightScore f v ∂(hf.law : Measure Velocity)) = 0
    rw [hf.integral_law]
    exact h.radialWeightScore_centered hd hf.pos hf.integrable

end FengWangKac.Sharp
