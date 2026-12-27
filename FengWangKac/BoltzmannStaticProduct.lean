import FengWangKac.BoltzmannStaticEntropy
import FengWangKac.BoltzmannSampleSquares

/-! # Product probabilities of exceptional inputs to the static tilt -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem base_integral (hf : PositiveDensity f) (F : Configuration n → ℝ) :
    (∫ V, F V ∂law (velocityLaw f) n) = ∫ V, F V * tensorDensity f V := by
  have h := ParticleFisher.integral_law (tensorDensity_integrable hf.integrable)
    (ae_of_all _ fun V => (tensorDensity_pos hf.pos V).le) F
  rw [hf.tensor_law] at h
  exact h

theorem base_mass (hf : PositiveDensity f) (hs : MeasurableSet S) :
    (law (velocityLaw f) n).real S = retained S (tensorDensity f) := by
  have h := base_integral hf (S.indicator (fun _ => 1))
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [h,retained]
  simp only [← indicator_mul_left,one_mul]

theorem base_tail (hf : PositiveDensity f) (hg : GaussianDatum f C a) (n : ℕ) :
    (law (velocityLaw f) n).real (lowEnergy (tailLevel C a) n)ᶜ ≤ exp (-2*(n:ℝ)) := by
  haveI := velocityLaw_prob hf
  have hs := (lowEnergy_sector (tailLevel C a) n).measurable
  rw [measureReal_compl hs,measureReal_univ_eq_one,base_mass hf hs]
  linarith [(hg.retained_bound n).1]

variable [IsProbabilityMeasure μ]

theorem any_probability (hh : MeasurableSet H) (n : ℕ) :
    (law μ n).real (anyHit H n) ≤ n * μ.real H := by
  have he : anyHit H n = ⋃ i : Fin n, (fun V : Configuration n => V i) ⁻¹' H := by
    ext V
    simp [anyHit]
  rw [he]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  have h (i : Fin n) : (law μ n).real ((fun V : Configuration n => V i) ⁻¹' H) = μ.real H := by
    rw [Measure.real,(eval_law μ i).measure_preimage hh.nullMeasurableSet]
    rfl
  simp [h]

theorem pair_probability (h : i ≠ j) (hp : MeasurableSet P) (hq : MeasurableSet Q) :
    (law μ n).real (extract i j ⁻¹' (P ×ˢ Q)) = μ.real P * μ.real Q := by
  have he : MeasurePreserving (extract i j) (law μ n) (μ.prod μ) := pair_law h μ
  rw [Measure.real,he.measure_preimage (hp.prod hq).nullMeasurableSet,Measure.prod_prod,
    ENNReal.toReal_mul]
  rfl

end Packets.Static

end FengWangKac.Boltzmann
