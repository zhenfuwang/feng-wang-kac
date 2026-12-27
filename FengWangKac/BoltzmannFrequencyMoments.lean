import FengWangKac.BoltzmannInverseTest

/-! # Uniform frequency integrals through the fifth moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

def weightedMoment (B : ℝ) (k : ℕ) :=
  momentBound B k + 4 * momentBound B (k+1) + 4 * momentBound B (k+2)

theorem LaplaceBound.weighted_moment [IsProbabilityMeasure ν] (h : LaplaceBound ν B) (k : ℕ) :
    Expected ν (fun ξ => (1+2*‖ξ‖)^2*‖ξ‖^k) (weightedMoment B k) := by
  have h₄ : (0:ℝ) ≤ 4 := by norm_num
  refine (((h.powers k).add ((h.powers (k+1)).scale h₄)).add
    ((h.powers (k+2)).scale h₄)).mono (by fun_prop) (fun _ => by positivity) (fun ξ => ?_)
  exact le_of_eq (by ring)

def frequencyConstant (a τ : ℝ) :=
  cubicConstant a τ * weightedMoment (a⁻¹) 3 + (3*τ/2)*weightedMoment (a⁻¹) 2

theorem relaxation_weight (ha : 0 < a) (hτ : 0 ≤ τ) :
    Expected (thermalLaw (inv_pos.mpr ha)) (fun ξ => (1+2*‖ξ‖)^2 * relaxationWeight a τ ξ)
      (frequencyConstant a τ) := by
  have hc := (cubicConstant_pos a τ).le
  have h := thermal_proxy (inv_pos.mpr ha)
  refine (((h.weighted_moment 3).scale hc).add ((h.weighted_moment 2).scale
    (show 0 ≤ 3*τ/2 by positivity))).mono (by unfold relaxationWeight; fun_prop)
    (fun _ => by unfold relaxationWeight; positivity) (fun ξ => ?_)
  unfold relaxationWeight
  exact le_of_eq (by ring)

theorem frequencyConstant_nonneg (ha : 0 < a) (hτ : 0 ≤ τ) : 0 ≤ frequencyConstant a τ := by
  have hc := (cubicConstant_pos a τ).le
  refine le_trans ?_ (relaxation_weight ha hτ).le
  exact integral_nonneg (fun _ => by unfold relaxationWeight; positivity)

theorem LaplaceBound.frequency_moments [IsProbabilityMeasure μ] (h : LaplaceBound μ τ)
    (hb : b.Cutoff) (ha : 0 < a) (ht : 0 ≤ t) :
    Expected (thermalLaw (inv_pos.mpr ha)) (frequencyWeight
      (fourier (wildCurve b μ t ∗ thermalLaw ha) -
        fourier (thermalLaw (add_pos_of_pos_of_nonneg ha (temperature_nonneg μ)))))
      (fourierDecay b t * frequencyConstant a τ) := by
  haveI := wild_prob (μ := μ) hb ht
  refine ((relaxation_weight ha h.nonnegative).scale (fourierDecay_pos b t).le).mono ?_
    (fun _ => by unfold frequencyWeight; positivity) (fun ξ => ?_)
  · have he := (fourier_continuous (μ := wildCurve b μ t ∗ thermalLaw ha)).sub
      (fourier_continuous (μ := thermalLaw (add_pos_of_pos_of_nonneg ha (temperature_nonneg μ))))
    unfold frequencyWeight
    exact Measurable.mul (by fun_prop) he.norm.measurable
  rw [frequencyWeight,Pi.sub_apply,fourier_thermal,mul_left_comm (fourierDecay b t)]
  exact mul_le_mul_of_nonneg_left (h.wild_thermal hb ha ht ξ) (by positivity)

end FengWangKac.Boltzmann
