import FengWangKac.BoltzmannScatteringLaw

/-! # Disintegration of the cutoff Maxwell gain operator for general input measures -/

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

def gainTest (b : Angular) (φ : Velocity → E) (p : Pair) :=
  ∫ σ, φ (outgoing p σ).1 ∂angleLaw b (incoming p)

theorem gainTest_eq (hb : b.Cutoff) (φ : Velocity → E) (p : Pair) :
    gainTest b φ p = ∫ σ, scatterDensity b (p,σ) • φ (firstAfter (p,σ)) ∂surface :=
  integral_angleLaw hb _ _

theorem measurable_gainTest [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hb : b.Cutoff) (hm : Measurable φ) : Measurable (gainTest b φ) := by
  simp only [funext (gainTest_eq hb φ)]
  exact ((measurable_scatterDensity b).smul (hm.comp measurable_firstAfter)).stronglyMeasurable.integral_prod_right'.measurable

variable [SFinite μ] [SFinite ν]

theorem integral_gainLaw (hb : b.Cutoff) (hi : Integrable φ (gainLaw b μ ν)) :
    (∫ v, φ v ∂gainLaw b μ ν) = ∫ p, gainTest b φ p ∂μ.prod ν := by
  have hj := (integrable_scatterLaw hb (φ ∘ firstAfter)).mp
    (hi.comp_measurable measurable_firstAfter)
  simp only [Function.comp_apply] at hj
  rw [gainLaw,integral_map measurable_firstAfter.aemeasurable hi.aestronglyMeasurable,
    integral_scatterLaw hb,integral_prod _ hj]
  exact integral_congr_ae (ae_of_all _ fun p => (gainTest_eq hb φ p).symm)

theorem gainLaw_expected (hb : b.Cutoff) (hm : Measurable P) (hp : ∀ v, 0 ≤ P v)
    (hf : ∀ p : Pair, Integrable (fun σ => P (outgoing p σ).1) (angleLaw b (incoming p)))
    (he : Expected (μ.prod ν) (gainTest b P) C) : Expected (gainLaw b μ ν) P C := by
  have hi : Integrable P (gainLaw b μ ν) := by
    rw [gainLaw,integrable_map_measure hm.aestronglyMeasurable measurable_firstAfter.aemeasurable,
      integrable_scatterLaw hb]
    apply (integrable_prod_iff ((measurable_scatterDensity b).smul
      (hm.comp measurable_firstAfter)).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun p => (integrable_angleLaw hb (incoming p) (fun σ => P (outgoing p σ).1)).mp (hf p)),?_⟩
    refine he.integrable.congr (ae_of_all _ fun p => ?_)
    rw [gainTest_eq hb]
    exact integral_congr_ae (ae_of_all _ fun σ => (Real.norm_of_nonneg
      (mul_nonneg (scatterDensity_nonneg hb (p,σ)) (hp (firstAfter (p,σ))))).symm)
  exact ⟨hi,(integral_gainLaw hb hi).trans_le he.le⟩

theorem gainTest_dual (hb : b.Cutoff) (p : Pair) (ξ : Velocity) (Φ : ℝ → E) :
    gainTest b (fun v => Φ ⟪v,ξ⟫_ℝ) p =
      ∫ σ, Φ (pairDot (outgoing (ξ,0) σ) p) ∂angleLaw b (incoming (ξ,0)) := by
  rw [gainTest,integral_angleLaw hb,integral_angleLaw hb]
  have he := pair_gain_dual p (ξ,0) (fun c z => (b.mass⁻¹ * b c) • Φ z)
  simpa only [pairDot,inner_zero_right,add_zero,angleDensity] using he

end FengWangKac.Boltzmann
