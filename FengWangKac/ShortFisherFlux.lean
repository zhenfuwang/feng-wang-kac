import FengWangKac.ShortFisherRoot

/-!
# Differentiation and integration by parts for the square-root functional

Each positive time has a neighborhood with a common integrable
majorant for the derivative. The square-root flux and its derivative
are integrable on the full velocity space.
-/

noncomputable section

open MeasureTheory Real InnerProductSpace Metric Filter
open scoped InnerProductSpace Topology

namespace FengWangKac
namespace ShortFisher

variable {f : Velocity → ℝ} {K a G H : ℝ}

theorem flux_integral (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (hK : 0 < K) :
    Integrable (velocityDivergence (flux f)) ∧
      (∫ v, velocityDivergence (flux f) v) = 0 := by
  let B := (3 * G + 5 * H) * K * fluxEnvelopeMass a
  let D := 90 * H * K * fluxEnvelopeMass a
  have hG := hb.gradient_nonneg
  have hH := hb.hessian_nonneg
  have hm := fluxEnvelopeMass_nonneg hw.pos
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hy : Differentiable ℝ (meanFlux f) := hb.weightedFlux_diff hw
  have hx := root_diff hd hp
  have hz : Differentiable ℝ (flux f) := hx.smul hy
  have hY (v) : ‖meanFlux f v‖ ≤ B := hb.weighted_norm hw v
  have hu := density_upper hw hd.continuous
  have hi := root_integrable hd.continuous hK hw.pos hu
  refine integral_velocityDivergence hz ?_ ?_
  · refine (hi.mul_const B).mono' hz.continuous.aestronglyMeasurable ?_
    filter_upwards with v
    rw [flux,norm_smul,Real.norm_of_nonneg (root_pos hp v).le]
    exact mul_le_mul_of_nonneg_left (hY v) (root_pos hp v).le
  · have hi' := MomentGrowth.integrable_of_upper 1 hx.continuous
      (fun v => (root_pos hp v).le) (half_pos hw.pos) (root_upper hK hu)
    refine (hi'.const_mul (D + G * B)).mono'
      (measurable_fderiv ℝ _).norm.aestronglyMeasurable ?_
    filter_upwards with v
    have h₁ : ‖fderiv ℝ (meanFlux f) v‖ ≤ D * bracket v := by
      unfold D
      rw [mul_right_comm _ (fluxEnvelopeMass a)]
      exact hb.weighted_derivative_norm hw v
    have hr := root_pos hp v
    have h₂ : ‖fderiv ℝ (root f) v‖ ≤ root f v * (G * bracket v) := by
      rw [← show ‖gradient (root f) v‖ = ‖fderiv ℝ (root f) v‖ from
        (toDual ℝ Velocity).symm.norm_map _, root_gradient hd hp,
        norm_smul,Real.norm_of_nonneg (div_nonneg hr.le zero_le_two)]
      exact mul_le_mul (half_le_self hr.le) (hb.gradient v) (norm_nonneg _) hr.le
    unfold flux
    rw [norm_norm,fderiv_fun_smul (hx v) (hy v)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,Real.norm_of_nonneg hr.le]
    have hv := bracket_pos v
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hr.le)
      (mul_le_mul h₂ (hY v) (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem rate_measurable (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v)
    (hb : FluxBounds f G H) (hw : FluxWeight f K a) (hK : 0 < K) :
    AEStronglyMeasurable (rate f) volume := by
  have hx := (root_diff hd hp).continuous
  have hy : Continuous (meanFlux f) := (hb.weightedFlux_diff hw).continuous
  rw [funext (flux_identity hd hp hb hw)]
  exact ((flux_integral hd hp hb hw hK).1.div_const 2).aestronglyMeasurable.add
    ((hx.mul (hb.diff.continuous.inner (𝕜 := ℝ) hy)).div_const 4).aestronglyMeasurable

end ShortFisher

namespace LocalLandauInputs
open ShortFisher

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem root_derivative (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    Integrable (rate (u t)) ∧
      HasDerivAt (fun s => ∫ v, root (u s) v) (∫ v, rate (u t) v) t := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  have hw := hp.fluxWeight hl hL
  have hK : 0 < L * exp (l/3) / (l/3) := by positivity
  have hi := root_integrable hd.continuous hK hw.pos (density_upper hw hd.continuous)
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    linarith
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (root (u s)) volume := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (h.continuous s hs.le).sqrt.aestronglyMeasurable
  have henv := integrable_entropyEnvelope (half_pos hw.pos)
    (meanDefectScale G H (L * exp (l/3) / (l/3)) (2*(l/3))) (√(L * exp (l/3) / (l/3)))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s => root (u s)) (F' := fun s => rate (u s)) (x₀ := t) ht hmeas
    hi (rate_measurable hd hp.pos hf hw hK)
    (ae_of_all _ fun v s hs => rate_bound (hb s hs).2.1
      ((hb s hs).1.fluxWeight hl hL) (hb s hs).2.2.continuous hK v)
    henv (ae_of_all _ fun v s hs => rate_derivative (h.divergence s (ht' s hs))
      (hb s hs).1.pos (hb s hs).2.2 (hb s hs).2.1 ((hb s hs).1.fluxWeight hl hL) v)

end LocalLandauInputs
end FengWangKac
