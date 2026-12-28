import FengWangKac.SharpBorelDivergence

/-! # Finite likelihood moments from the extended Radon-Nikodym integral -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology ENNReal

namespace FengWangKac.Sharp.Borel

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]
    {μ : Measure E} {ν : Measure G} {g : E → G}
    {n k r : ℕ} {p M : ℝ}

def likelihood (P μ : Measure E) (x : E) := (P.rnDeriv μ x).toReal

variable {P : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem likelihood_measurable (P μ : Measure E) : Measurable (likelihood P μ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem likelihood_eq (ha : P ≪ μ) : P = weighted μ (likelihood P μ) := by
  refine (Measure.withDensity_rnDeriv_eq P μ ha).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [Measure.rnDeriv_lt_top P μ] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

omit [IsProbabilityMeasure μ] in
theorem likelihood_power (hp : 0 ≤ p) (hm : 0 ≤ M)
    (hb : (∫⁻ x, (P.rnDeriv μ x)^p ∂μ) ≤ ENNReal.ofReal M) :
    Integrable (fun x => likelihood P μ x ^ p) μ ∧ (∫ x, likelihood P μ x ^ p ∂μ) ≤ M := by
  have hr := (likelihood_measurable P μ).pow_const p
  have hn : 0 ≤ᵐ[μ] (fun x => likelihood P μ x ^ p) :=
    ae_of_all _ fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have he : (∫⁻ x, ENNReal.ofReal (likelihood P μ x ^ p) ∂μ) ≤ ENNReal.ofReal M := by
    refine (lintegral_congr_ae ?_).trans_le hb
    filter_upwards [Measure.rnDeriv_lt_top P μ] with x hx
    rw [likelihood,ENNReal.toReal_rpow,ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg hp hx.ne)]
  refine ⟨⟨hr.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
    (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hr.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hm)

end FengWangKac.Sharp.Borel
