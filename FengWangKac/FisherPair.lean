import FengWangKac.FisherPairIntegrability
import FengWangKac.FisherPairCutoff

/-!
# Lifting the Fisher derivative to the pair defect

In the pairing with the first multiplier, the directed term in the
second variable has zero integral. The other term gives the Landau
mass divergence. Swapping the variables gives the same identity for
the second multiplier and accounts for the factor one half.
-/

noncomputable section
open MeasureTheory Real Metric

namespace FengWangKac

namespace FisherPair

variable {f : Velocity → ℝ} {G H l L : ℝ}

theorem first_integral (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : ContDiff ℝ (1+1) f) (h : FluxBounds f G H) :
    (∫ p, first f p ∂volume.prod volume) =
      ∫ v, fisherMultiplier f v * velocityDivergence (landauMassFlux f) v := by
  have hi := first_integrable hl hL hp hc.continuous h
  have hj := directed_integrable hl hL hp hc.continuous h
    (measurable_const (a := (1:ℝ))) zero_le_one (by
      intro v w
      rw [norm_one,one_mul]
      exact one_le_pow₀ ((bracket_ge_one v).trans (le_max_left _ _)))
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hj.prod_left_ae] with v hv
  have ht : Integrable (fun w => directedDefect f w v * f w) := by
    refine (hv.mul_const (f v)⁻¹).congr (ae_of_all _ fun w => ?_)
    simp [mul_assoc, (hp.pos v).ne']
  have hw := hp.fluxWeight hl hL
  obtain ⟨hk,hm⟩ := mean h hw v
  have he : (fun w => first f (v,w)) = fun w => fisherMultiplier f v * f v *
      (directedDefect f v w * f w + directedDefect f w v * f w) := by
    funext w
    simp only [first,pairDefect]
    ring
  rw [he,integral_const_mul,integral_add hk ht,hm,directed_zero hc hp.pos h v ht,add_zero]
  have hd : DifferentiableAt ℝ (meanFlux f) v := h.weightedFlux_diff hw v
  have heq : velocityDivergence (landauMassFlux f) v = f v * meanDefect f v :=
    meanDefect_divergence (hc.differentiable (by simp)) hp.pos hd
  rw [heq, mul_assoc]

theorem integral (hl : 0 < l) (hL : 0 < L) (hp : GaussianProfile l L f)
    (hc : ContDiff ℝ (1+1) f) (h : FluxBounds f G H) :
    (∫ p, fisherPair f p) =
      2 * ∫ v, fisherMultiplier f v * velocityDivergence (landauMassFlux f) v := by
  have hi := first_integrable hl hL hp hc.continuous h
  have hj : Integrable (fun p => first f p.swap) (volume.prod volume) := hi.swap
  rw [Measure.volume_eq_prod,pair_eq,integral_add hi hj,integral_prod_swap,
    first_integral hl hL hp hc h,two_mul]

end FisherPair

/-- The symmetric two-particle representation at every positive time. -/
theorem LocalLandauInputs.fisher_pair_derivative {a : InitialBounds}
    {u : ℝ → Velocity → ℝ} (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 < t) :
    Integrable (fisherPair (u t)) ∧
    HasDerivAt (fun s => ∫ v, ‖logGradient (u s) v‖ ^ 2 * u s v)
      ((∫ p, fisherPair (u t) p) / 2) t := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,_⟩ := hb t (mem_ball_self ht)
  have hc := h.space t ht
  refine ⟨FisherPair.pair_integrable hl hL hp hc.continuous hf,?_⟩
  rw [FisherPair.integral hl hL hp hc hf, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h.fisher_derivative t ht

end FengWangKac
