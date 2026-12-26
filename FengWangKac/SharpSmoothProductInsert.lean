import FengWangKac.LargeNumbersPivot

/-!
# Lifting a conditional estimate to the product space

We integrate the newly inserted velocity first. This allows the use of
conditional estimates in which lower-dimensional integrability is
known only for the majorant.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {n : ℕ}

theorem insert_moment_bound {A : Configuration (n+1) → ℝ} {B : Configuration n → ℝ}
    (hc : Continuous A) (hp : ∀ V, 0 ≤ A V) (hi : Integrable B)
    (hb : ∀ W, Integrable (fun v => A (insertVelocity 0 v W)) ∧
      (∫ v, A (insertVelocity 0 v W)) ≤ B W) :
    Integrable A ∧ (∫ V, A V) ≤ ∫ W, B W := by
  let E : Velocity × Configuration n ≃ᵐ Configuration (n+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => Velocity) 0).symm
  have hE : MeasurePreserving E := (volume_preserving_piFinSuccAbove (fun _ => Velocity) 0).symm
  have ha : AEStronglyMeasurable (A ∘ E) (volume.prod volume) :=
    hc.aestronglyMeasurable.comp_measurePreserving hE
  have he : Integrable (A ∘ E) (volume.prod volume) := by
    refine (integrable_prod_iff' ha).mpr ⟨ae_of_all _ fun W => (hb W).1,?_⟩
    refine hi.mono' ha.norm.prod_swap.integral_prod_right' (ae_of_all _ fun W => ?_)
    dsimp only
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    change (∫ v, ‖A (insertVelocity 0 v W)‖) ≤ B W
    simp_rw [Real.norm_of_nonneg (hp _)]
    exact (hb W).2
  refine ⟨(hE.integrable_comp_emb E.measurableEmbedding).mp he,?_⟩
  rw [← hE.integral_comp' A]
  change (∫ p, (A ∘ E) p ∂(volume.prod volume)) ≤ _
  rw [integral_prod_symm _ he]
  exact integral_mono he.integral_prod_right hi (fun W => (hb W).2)

end FengWangKac.Sharp
