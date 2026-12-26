import FengWangKac.FisherCoordinatesLimit
import FengWangKac.RotationPair

/-!
# Passing the angular inequality to the Fisher pair

The angular integral with the two cutoffs converges to one quarter
of the full pair integral. The factor is the product of the inverse
Jacobian and the factor two in the pair identity. At zero relative
velocity the regularized kernel vanishes.
-/

noncomputable section
open MeasureTheory Real Filter
open scoped ContDiff Topology

namespace FengWangKac.Rotation

variable {f : Velocity → ℝ}

theorem fisherPair_cutoff_tendsto (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (fisherPair f)) :
    Tendsto (fun s : ℝ => ∫ c, ∫ r,
      mask s c * (kernel s r * (lap (centeredProduct f c) r *
        (variation (fun y => log (centeredProduct f y r)) c +
         variation (fun y => log (centeredProduct f c y)) r))))
      (𝓝[>] 0) (𝓝 ((∫ p, fisherPair f p) / 4)) := by
  have ht := centered_integral_tendsto (hi.const_mul 2)
  rw [integral_const_mul,show 2 * (∫ p, fisherPair f p) / 8 = (∫ p, fisherPair f p) / 4 by ring] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (ae_of_all _ fun c =>
    integral_congr_ae (ae_of_all _ fun r => ?_))
  by_cases hr : r = 0
  · simp [kernel,hr]
  have hnorm := norm_pos_iff.mpr hr
  dsimp only
  rw [fisherPair_centered hf hp c r hr]
  field_simp

theorem fisherPair_nonpos_of_cutoff (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (hi : Integrable (fisherPair f)) {B : ℝ}
    (hb : ∀ s : ℝ, 0 < s → (∫ c, ∫ r,
      mask s c * (kernel s r * (lap (centeredProduct f c) r *
        (variation (fun y => log (centeredProduct f y r)) c +
         variation (fun y => log (centeredProduct f c y)) r)))) ≤ B * s^2) :
    (∫ p, fisherPair f p) ≤ 0 := by
  have hs : Tendsto (fun s : ℝ => B * s^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => B * s^2) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have h := le_of_tendsto_of_tendsto (fisherPair_cutoff_tendsto hf hp hi) hs
    ((show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).mono hb)
  linarith only [h]

end FengWangKac.Rotation
