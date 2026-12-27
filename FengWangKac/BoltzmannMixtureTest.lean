import FengWangKac.BoltzmannWildSeries

/-! # Test functions of two independent mixtures and normalized Maxwell gains -/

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
variable {ι : Type*} {d : ι → ℝ} {m : ι → Measure Velocity}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem prob_integral_bound {α : Type*} [MeasurableSpace α] {ρ₀ : Measure α}
    [IsProbabilityMeasure ρ₀] {Φ : α → E} (h : ∀ v, ‖Φ v‖ ≤ C) :
    ‖∫ v, Φ v ∂ρ₀‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (ae_of_all _ h)).trans_eq (by simp)

theorem mixture_integral (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (hm : ∀ i, IsProbabilityMeasure (m i)) (hφ : Measurable φ) (h : ∀ v, ‖φ v‖ ≤ C) :
    (∫ v, φ v ∂mixture d m) = ∑' i, d i • ∫ v, φ v ∂m i := by
  haveI := mixture_prob hd hs hm
  exact (hasSum_mixture hd (Integrable.of_bound hφ.aestronglyMeasurable C
    (ae_of_all _ h))).tsum_eq.symm

theorem mixture_prod_integral {Φ : Pair → E} (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (hm : ∀ i, IsProbabilityMeasure (m i)) (hφ : Measurable Φ) (h : ∀ p, ‖Φ p‖ ≤ C) :
    (∫ p, Φ p ∂(mixture d m).prod (mixture d m)) =
      ∑' i, ∑' j, (d i*d j) • ∫ p, Φ p ∂(m i).prod (m j) := by
  haveI := mixture_prob hd hs hm
  have hi (μ ν : Measure Velocity) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
      Integrable Φ (μ.prod ν) :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ h)
  rw [integral_prod _ (hi _ _),mixture_integral hd hs hm
    hφ.stronglyMeasurable.integral_prod_right'.measurable
    (fun v => prob_integral_bound (C := C) fun w => h (v,w))]
  refine tsum_congr fun i => ?_
  haveI := hm i
  rw [← integral_prod _ (hi _ _),integral_prod_symm _ (hi _ _),
    mixture_integral hd hs hm hφ.stronglyMeasurable.integral_prod_left'.measurable
      (fun w => prob_integral_bound (C := C) fun v => h (v,w)),← tsum_const_smul'']
  refine tsum_congr fun j => ?_
  haveI := hm j
  rw [integral_prod_symm _ (hi _ _),smul_smul]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem gainTest_bound (hb : b.Cutoff) (h : ∀ v, ‖φ v‖ ≤ C) (p : Pair) :
    ‖gainTest b φ p‖ ≤ C := by
  haveI := angleLaw_prob hb (incoming p)
  exact prob_integral_bound (fun σ => h (outgoing p σ).1)

theorem gain_mixture_integral (hb : b.Cutoff) (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (hm : ∀ i, IsProbabilityMeasure (m i)) (hφ : Measurable φ) (h : ∀ v, ‖φ v‖ ≤ C) :
    (∫ v, φ v ∂gainLaw b (mixture d m) (mixture d m)) =
      ∑' i, ∑' j, (d i*d j) • ∫ v, φ v ∂gainLaw b (m i) (m j) := by
  haveI := mixture_prob hd hs hm
  have hi (μ ν : Measure Velocity) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
      Integrable φ (gainLaw b μ ν) := by
    haveI := gainLaw_prob (μ := μ) (ν := ν) hb
    exact Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ h)
  rw [integral_gainLaw hb (hi _ _),mixture_prod_integral hd hs hm
    (measurable_gainTest hb hφ) (gainTest_bound hb h)]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  haveI := hm i
  haveI := hm j
  rw [integral_gainLaw hb (hi _ _)]

end FengWangKac.Boltzmann
