import FengWangKac.BoltzmannThermalFourier

/-! # Gaussian convolution commutes with the Maxwell gain and the cutoff equation -/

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

theorem thermal_gain [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : b.Cutoff) (ha : 0 < a) :
    gainLaw b (μ ∗ thermalLaw ha) (ν ∗ thermalLaw ha) = gainLaw b μ ν ∗ thermalLaw ha := by
  haveI := gainLaw_prob (μ := μ) (ν := ν) hb
  haveI := gainLaw_prob (μ := μ ∗ thermalLaw ha) (ν := ν ∗ thermalLaw ha) hb
  apply fourier_ext
  intro ξ
  rw [fourier_gain hb,fourier_conv,fourier_gain hb,fourier_thermal,transformedGain,
    transformedGain,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [splitProduct,fourier_conv,fourier_thermal]
  rw [mul_mul_mul_comm,split_thermal]

def smoothTest (ν : Measure Velocity) [IsProbabilityMeasure ν] (P : UnitTest) : UnitTest := by
  refine ⟨fun v => ∫ y, P.val (v+y) ∂ν,?_,?_⟩
  · exact (P.property.1.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  exact fun v => prob_integral_bound (fun y => P.property.2 (v+y))

theorem smoothTest_mean [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (P : UnitTest) :
    meanTest (μ ∗ ν) P.val = meanTest μ (smoothTest ν P).val :=
  integral_conv (Integrable.of_bound P.property.1.aestronglyMeasurable 1
    (ae_of_all _ P.property.2))

theorem MeasureEquation.thermal (h : MeasureEquation b m) (hb : b.Cutoff) (ha : 0 < a) :
    MeasureEquation b (fun t => m t ∗ thermalLaw ha) := by
  constructor
  · intro t ht
    haveI := h.prob t ht
    infer_instance
  intro P t ht
  haveI := h.prob t ht
  haveI := gainLaw_prob (μ := m t) (ν := m t) hb
  rw [thermal_gain hb ha,smoothTest_mean (μ := gainLaw b (m t) (m t)),smoothTest_mean (μ := m t)]
  refine (h.derivative (smoothTest (thermalLaw ha) P) t ht).congr ?_ (smoothTest_mean P)
  intro s hs
  haveI := h.prob s hs
  exact smoothTest_mean P

theorem wild_factor [IsProbabilityMeasure μ] (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ t) :
    wildCurve b (μ ∗ thermalLaw ha) t = wildCurve b μ t ∗ thermalLaw ha := by
  have h := ((wild_solution (μ := μ) hb).thermal hb ha).eq_wild hb ht
  rw [wild_zero] at h
  exact h.symm

end FengWangKac.Boltzmann
