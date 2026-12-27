import FengWangKac.BoltzmannAngularLaw

/-! # Scattering any input pair law, including measures on the diagonal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}

def scatterDensity (b : Angular) (z : Event) := angleDensity b (incoming z.1) z.2

def scatterLaw (b : Angular) (π₀ : Measure Pair) :=
  (π₀.prod surface).withDensity (fun z => ENNReal.ofReal (scatterDensity b z))

def firstAfter (z : Event) := (outgoing z.1 z.2).1

def gainLaw (b : Angular) (μ ν : Measure Velocity) :=
  (scatterLaw b (μ.prod ν)).map firstAfter

theorem measurable_firstAfter : Measurable firstAfter :=
  continuous_outgoing.fst.measurable

theorem measurable_scatterDensity (b : Angular) : Measurable (scatterDensity b) :=
  measurable_const.mul (b.measurable.comp measurable_cosine)

theorem scatterDensity_nonneg (hb : b.Cutoff) (z : Event) : 0 ≤ scatterDensity b z :=
  angleDensity_nonneg hb _ _

theorem scatterDensity_integrable [IsFiniteMeasure π₀] (hb : b.Cutoff) :
    Integrable (scatterDensity b) (π₀.prod surface) := by
  apply (integrable_prod_iff (measurable_scatterDensity b).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun p => angleDensity_integrable hb (incoming p)),?_⟩
  simp only [scatterDensity,Real.norm_of_nonneg (angleDensity_nonneg hb _ _),
    angleDensity_mass hb]
  exact integrable_const _

theorem scatterLaw_prob [IsProbabilityMeasure π₀] (hb : b.Cutoff) :
    IsProbabilityMeasure (scatterLaw b π₀) := by
  refine ⟨?_⟩
  rw [scatterLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (scatterDensity_integrable hb)
      (ae_of_all _ (scatterDensity_nonneg hb)),integral_prod _ (scatterDensity_integrable hb)]
  simp only [scatterDensity,angleDensity_mass hb]
  simp

theorem gainLaw_prob [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hb : b.Cutoff) :
    IsProbabilityMeasure (gainLaw b μ ν) := by
  haveI := scatterLaw_prob (π₀ := μ.prod ν) hb
  exact Measure.isProbabilityMeasure_map measurable_firstAfter.aemeasurable

theorem integrable_scatterLaw (hb : b.Cutoff) (Φ : Event → E) :
    Integrable Φ (scatterLaw b π₀) ↔
      Integrable (fun z => scatterDensity b z • Φ z) (π₀.prod surface) := by
  rw [scatterLaw,integrable_withDensity_iff_integrable_smul₀'
    (measurable_scatterDensity b).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (scatterDensity_nonneg hb _)]

theorem integral_scatterLaw (hb : b.Cutoff) (Φ : Event → E) :
    (∫ z, Φ z ∂scatterLaw b π₀) =
      ∫ z, scatterDensity b z • Φ z ∂π₀.prod surface := by
  rw [scatterLaw,integral_withDensity_eq_integral_toReal_smul₀
    (measurable_scatterDensity b).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (scatterDensity_nonneg hb _)]

end FengWangKac.Boltzmann
