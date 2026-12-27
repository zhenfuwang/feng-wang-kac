import FengWangKac.BoltzmannMixtureTest

/-! # Total variation control for the bilinear Maxwell gain on probability measures -/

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
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

def VariationBound (μ ν : Measure Velocity) (A : ℝ) :=
  ∀ φ : Velocity → ℝ, Measurable φ → (∀ v, ‖φ v‖ ≤ 1) →
    (∫ v, φ v ∂μ) - (∫ v, φ v ∂ν) ≤ A

theorem VariationBound.symm (h : VariationBound μ ν A) : VariationBound ν μ A := by
  intro φ hφ hv
  have hi := h (fun v => -φ v) hφ.neg (fun v => by rw [norm_neg]; exact hv v)
  rw [integral_neg,integral_neg] at hi
  linarith

theorem variation_trivial [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    VariationBound μ ν 2 := by
  intro φ hφ h
  have hμ : ‖∫ v, φ v ∂μ‖ ≤ 1 := prob_integral_bound h
  have hν : ‖∫ v, φ v ∂ν‖ ≤ 1 := prob_integral_bound h
  rw [Real.norm_eq_abs] at hμ hν
  exact (sub_le_sub (le_trans (le_abs_self _) hμ) (neg_le.mp
    ((neg_le_abs _).trans hν))).trans (by norm_num)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem VariationBound.gain_left (h : VariationBound μ ν A) (hb : b.Cutoff)
    (ρ : Measure Velocity) [IsProbabilityMeasure ρ] :
    VariationBound (gainLaw b μ ρ) (gainLaw b ν ρ) A := by
  intro φ hφ hv
  have hm := measurable_gainTest hb hφ
  have hg := gainTest_bound hb hv
  have he (η : Measure Velocity) [IsProbabilityMeasure η] :
      (∫ v, φ v ∂gainLaw b η ρ) = ∫ v, ∫ w, gainTest b φ (v,w) ∂ρ ∂η := by
    haveI := gainLaw_prob (μ := η) (ν := ρ) hb
    rw [integral_gainLaw hb (Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hv))]
    exact integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hg))
  rw [he,he]
  exact h _ hm.stronglyMeasurable.integral_prod_right'.measurable
    (fun v => prob_integral_bound (fun w => hg (v,w)))

theorem VariationBound.gain_right (h : VariationBound μ ν A) (hb : b.Cutoff)
    (ρ : Measure Velocity) [IsProbabilityMeasure ρ] :
    VariationBound (gainLaw b ρ μ) (gainLaw b ρ ν) A := by
  intro φ hφ hv
  have hm := measurable_gainTest hb hφ
  have hg := gainTest_bound hb hv
  have he (η : Measure Velocity) [IsProbabilityMeasure η] :
      (∫ v, φ v ∂gainLaw b ρ η) = ∫ w, ∫ v, gainTest b φ (v,w) ∂ρ ∂η := by
    haveI := gainLaw_prob (μ := ρ) (ν := η) hb
    rw [integral_gainLaw hb (Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hv))]
    exact integral_prod_symm _ (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hg))
  rw [he,he]
  exact h _ hm.stronglyMeasurable.integral_prod_left'.measurable
    (fun w => prob_integral_bound (fun v => hg (v,w)))

theorem VariationBound.gain (h : VariationBound μ ν A) (hb : b.Cutoff) :
    VariationBound (gainLaw b μ μ) (gainLaw b ν ν) (2*A) := by
  intro φ hφ hv
  linarith only [h.gain_left hb μ φ hφ hv,h.gain_right hb ν φ hφ hv]

end FengWangKac.Boltzmann
