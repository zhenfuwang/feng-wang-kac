import FengWangKac.BoltzmannHSLxlAverage

/-! # Majorants for smoothing a projected distribution -/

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

variable {a : ℝ → H} {A : Coordinates H E}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {m : Measure E} [m.IsAddHaarMeasure]

variable {P : Game A} {q : Localizer m r}

variable {F : E → ℝ} {X : Cloud A Ω T C}
variable {Y : Type} [NormedAddCommGroup Y]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : Ω → Y} {Z : Ω → E} {G : E → Y → ℝ}

open Metric

def localWeight (F : E → ℝ) (R r : ℝ) : E → ℝ :=
  (closedBall 0 (R+r)).indicator (fun z => ‖F z‖)

theorem local_int (hF : Continuous F) (R r : ℝ) : Integrable (localWeight F R r) m :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (hF.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem point_bound (hg : ∀ x v, ‖G x v‖ ≤ K*‖v‖)
    (hs : ∀ x v, r < ‖x‖ → G x v = 0) (F : E → ℝ)
    (hy : ‖y‖ ≤ R) (z : E) (v : Y) :
    ‖F z * G (y-z) v‖ ≤ K*‖v‖ * localWeight F R r z := by
  by_cases h : z ∈ closedBall (0:E) (R+r)
  · rw [localWeight,indicator_of_mem h,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _)
  have hh : r < ‖y-z‖ := by
    rw [mem_closedBall,dist_zero_right] at h
    have ht := norm_le_norm_add_norm_sub y z
    linarith
  simp [hs _ _ hh,localWeight,h]

theorem localization (hF : Continuous F) (hz : Measurable Z)
    (hr : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ R) (hb : Integrable B μ)
    (hc : Continuous (Function.uncurry G))
    (hg : ∀ x v, ‖G x v‖ ≤ K*‖v‖) (hs : ∀ x v, r < ‖x‖ → G x v = 0) :
    Integrable (fun p : Ω × E => F p.2 * G (Z p.1-p.2) (B p.1)) (μ.prod m) := by
  have hm : AEStronglyMeasurable (fun p : Ω × E => Z p.1-p.2) (μ.prod m) :=
    ((hz.comp measurable_fst).sub measurable_snd).aestronglyMeasurable
  have ht := (hb.norm.const_mul K).mul_prod (local_int (m := m) hF R r)
  refine ht.mono' (((hF.measurable.comp measurable_snd).aestronglyMeasurable).mul
    (hc.comp_aestronglyMeasurable (hm.prodMk hb.aestronglyMeasurable.comp_fst))) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with p hp
  exact point_bound hg hs F hp _ _

end Transport
end FengWangKac.Boltzmann
