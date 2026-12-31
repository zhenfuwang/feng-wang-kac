import FengWangKac.BoltzmannHSLxkSelection

/-! # Differentiating parameter averages through the initial endpoint -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

variable {μ : Measure Ω} {F D : Ω → ℝ → ℝ} {b : Ω → ℝ}

theorem differentiate_halfline
    (hf : ∀ t, 0 ≤ t → Integrable (fun ω => F ω t) μ)
    (hd : ∀ t, 0 ≤ t → Integrable (fun ω => D ω t) μ)
    (hh : ∀ ω t, 0 ≤ t → HasDerivWithinAt (F ω) (D ω t) (Ici 0) t)
    (hc : ∀ ω, ContinuousOn (D ω) (Ici 0))
    (hi : Integrable b μ) (hb : ∀ ω t, 0 ≤ t → ‖D ω t‖ ≤ b ω) :
    (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∫ ω, F ω s ∂μ)
      (∫ ω, D ω t ∂μ) (Ici 0) t) ∧
    ContinuousOn (fun s => ∫ ω, D ω s ∂μ) (Ici 0) := by
  constructor
  · intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hm : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t,
        AEStronglyMeasurable (fun ω => slope (F ω) t s) μ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [slope_def_field]
      exact (((hf s hs.1).sub (hf _ ht)).div_const _).aestronglyMeasurable
    have hl : ∀ᶠ s in 𝓝[Ici 0 \ {t}] t, ∀ᵐ ω ∂μ, ‖slope (F ω) t s‖ ≤ b ω := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine .of_forall fun ω => ?_
      have hh' := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hh ω) (hb ω) (show t ∈ Ici (0:ℝ) from ht) hs.1
      rw [slope_def_field,norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr hh'
    have hn := tendsto_integral_filter_of_dominated_convergence b hm hl hi
      (f := fun ω => D ω t)
      (.of_forall fun ω => hasDerivWithinAt_iff_tendsto_slope.mp (hh ω t ht))
    refine hn.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field,integral_div,integral_sub (hf s hs.1) (hf _ ht)]
  intro t ht
  refine tendsto_integral_filter_of_dominated_convergence (F := fun s ω => D ω s) b ?_ ?_ hi
    (.of_forall fun ω => hc ω t ht)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hd s hs).aestronglyMeasurable
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact .of_forall fun ω => hb ω _ hs

end Transport
end FengWangKac.Boltzmann
