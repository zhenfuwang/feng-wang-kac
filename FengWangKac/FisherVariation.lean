import FengWangKac.FisherVariationContinuity
import FengWangKac.FisherVariationSlope

/-!
# First variation of Fisher information along the Landau flow

The exact two-density identity is applied before taking the time
derivative. Dominated convergence on the resulting difference
quotients needs no bound on third spatial derivatives.
-/

noncomputable section
open MeasureTheory Real Metric Filter Set
open scoped Topology

namespace FengWangKac.LocalLandauInputs

open FisherVariation

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ}

theorem fisher_rate_integrable (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    Integrable (fun v =>
      (-2 * velocityDivergence (logGradient (u t)) v - ‖logGradient (u t) v‖ ^ 2) *
        velocityDivergence (landauMassFlux (u t)) v) := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  have hi := (hf.massFlux_integral (hp.fluxWeight hl hL) hd hp.pos).1
  simp_rw [← test_self]
  refine (integrable_entropyEnvelope (hp.fluxWeight hl hL).pos
    (6*H + G^2) (scale l L G H)).mono'
    ((continuous_test_self h ht).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with v
  have he := test_bound hf hf v
  rw [norm_mul]
  exact mul_le_mul he (density_derivative_bound hl hL hp hf hd v) (norm_nonneg _)
    ((norm_nonneg _).trans he)

theorem fisher_derivative (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ v, ‖logGradient (u s) v‖ ^ 2 * u s v)
      (∫ v, (-2 * velocityDivergence (logGradient (u t)) v - ‖logGradient (u t) v‖ ^ 2) *
        velocityDivergence (landauMassFlux (u t)) v) t := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  let I := fun r => ∫ v, ‖logGradient (u r) v‖ ^ 2 * u r v
  let Q := fun (s : ℝ) (v : Velocity) => test (u s) (u t) v * slope (fun r => u r v) t s
  let D := fun v => test (u t) (u t) v * velocityDivergence (landauMassFlux (u t)) v
  have hq (s : ℝ) (hs : s ∈ ball t t) :
      Integrable (Q s) ∧ (∫ v, Q s v) = slope I t s := by
    obtain ⟨hp',hf',hd'⟩ := hb s hs
    obtain ⟨hi,he⟩ := difference (hp'.fluxWeight hl hL) (hp.fluxWeight hl hL)
      hd' hd hp'.pos hp.pos hf' hf
    have heq : Q s = fun v => (test (u s) (u t) v * (u s v - u t v)) / (s-t) := by
      funext v
      unfold Q
      rw [slope_def_field,← mul_div_assoc]
    rw [heq,integral_div,he,slope_def_field]
    exact ⟨hi.div_const _,rfl⟩
  have hs : ∀ᶠ s in 𝓝[≠] t, s ∈ ball t t := nhdsWithin_le_nhds (ball_mem_nhds _ ht)
  have hlm : Tendsto (fun s => ∫ v, Q s v) (𝓝[≠] t) (𝓝 (∫ v, D v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (entropyEnvelope (6*H + G^2) (scale l L G H) (2*(l/3)))
      (hs.mono fun s h₁ => (hq s h₁).1.aestronglyMeasurable) ?_
      (integrable_entropyEnvelope (hp.fluxWeight hl hL).pos _ _) ?_
    · filter_upwards [hs,self_mem_nhdsWithin] with s h₁ h₂
      exact ae_of_all _ (slope_bound h ht hl hL hb h₁ h₂)
    · filter_upwards with v
      have hc := (continuous_test (t := t) h v).continuousAt (Ioi_mem_nhds ht)
      have he : HasDerivAt (fun s => u s v)
          (velocityDivergence (landauMassFlux (u t)) v) t := h.divergence t ht v
      exact hc.continuousWithinAt.tendsto.mul (hasDerivAt_iff_tendsto_slope.mp he)
  simp_rw [← test_self]
  exact hasDerivAt_iff_tendsto_slope.mpr
    (hlm.congr' (hs.mono fun s h₁ => (hq s h₁).2))

end FengWangKac.LocalLandauInputs
