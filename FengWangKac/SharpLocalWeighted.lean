import FengWangKac.SharpLocalTests

/-!
# From bounded tests to arbitrary measurable tests under a density

The equality of weighted integrals of bounded tests identifies the
pushforward measure. This also transports integrability, which is
needed when the test is the logarithm of a conditional density.
-/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp
open Rosenthal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {r : α → ℝ} {s : β → ℝ} {e : α → β}

def weighted (μ : Measure α) (r : α → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (r x))

theorem integral_weighted (hi : Integrable r μ) (hn : 0 ≤ᵐ[μ] r) (g : α → ℝ) :
    (∫ x, g x ∂weighted μ r) = ∫ x, r x * g x ∂μ := by
  rw [weighted,integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem integrable_weighted (hi : Integrable r μ) (hn : 0 ≤ᵐ[μ] r) (g : α → ℝ) :
    Integrable g (weighted μ r) ↔ Integrable (fun x => r x * g x) μ := by
  rw [weighted,integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem weighted_map (hi : Integrable r μ) (hn : 0 ≤ᵐ[μ] r)
    (hj : Integrable s ν) (hs : 0 ≤ᵐ[ν] s) (he : Measurable e)
    (h : ∀ g : β → ℝ, Test g → (∫ x, r x * g (e x) ∂μ) = ∫ y, s y * g y ∂ν) :
    MeasurePreserving e (weighted μ r) (weighted ν s) := by
  letI : IsFiniteMeasure (weighted μ r) := isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  letI : IsFiniteMeasure (weighted ν s) := isFiniteMeasure_withDensity_ofReal hj.hasFiniteIntegral
  refine ⟨he,Measure.ext fun U hu => ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((weighted μ r).map e).real U = (weighted ν s).real U
  have ht : Test (U.indicator (1 : β → ℝ)) := by
    refine ⟨measurable_one.indicator hu,1,fun x => ?_⟩
    by_cases hx : x ∈ U <;> simp [hx]
  rw [← integral_indicator_one hu,← integral_indicator_one hu,
    integral_map he.aemeasurable ht.meas.aestronglyMeasurable,
    integral_weighted hi hn,integral_weighted hj hs]
  exact h _ ht

theorem weighted_observable (hi : Integrable r μ) (hn : 0 ≤ᵐ[μ] r)
    (hj : Integrable s ν) (hs : 0 ≤ᵐ[ν] s)
    (he : MeasurePreserving e (weighted μ r) (weighted ν s))
    {g : β → ℝ} (hg : Measurable g) :
    (Integrable (fun x => r x * g (e x)) μ ↔ Integrable (fun y => s y * g y) ν) ∧
      (∫ x, r x * g (e x) ∂μ) = ∫ y, s y * g y ∂ν := by
  constructor
  · rw [← integrable_weighted hj hs,← he.integrable_comp hg.aestronglyMeasurable,
      integrable_weighted hi hn]
    rfl
  · rw [← integral_weighted hj hs,← he.map_eq,
      integral_map he.measurable.aemeasurable hg.aestronglyMeasurable,integral_weighted hi hn]

end FengWangKac.Sharp
