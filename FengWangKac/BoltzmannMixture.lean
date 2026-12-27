import FengWangKac.BoltzmannLaplaceMoment

/-! # Positive mixtures of probability measures and their unbounded Laplace tests -/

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

def mixture (d : ι → ℝ) (m : ι → Measure Velocity) :=
  Measure.sum (fun i => ENNReal.ofReal (d i) • m i)

theorem mixture_prob (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (hm : ∀ i, IsProbabilityMeasure (m i)) : IsProbabilityMeasure (mixture d m) := by
  refine ⟨?_⟩
  rw [mixture,Measure.sum_apply _ MeasurableSet.univ]
  have he (i) : (ENNReal.ofReal (d i) • m i) Set.univ = ENNReal.ofReal (d i) := by
    haveI := hm i
    simp
  simp only [he,← ENNReal.ofReal_tsum_of_nonneg hd hs.summable,hs.tsum_eq,ENNReal.ofReal_one]

theorem hasSum_mixture (hd : ∀ i, 0 ≤ d i) (hi : Integrable φ (mixture d m)) :
    HasSum (fun i => d i • ∫ v, φ v ∂m i) (∫ v, φ v ∂mixture d m) := by
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal (hd _)] using
    (hasSum_integral_measure (μ := fun i => ENNReal.ofReal (d i) • m i) hi)

theorem mixture_expected (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (hP : Measurable P) (hp : ∀ v, 0 ≤ P v) (he : ∀ i, Expected (m i) P C) :
    Expected (mixture d m) P C := by
  have hb : (∫⁻ v, ENNReal.ofReal (P v) ∂mixture d m) ≤ ENNReal.ofReal C := by
    rw [mixture,lintegral_sum_measure]
    refine le_trans (b := ∑' i, ENNReal.ofReal (d i) * ENNReal.ofReal C) ?_ ?_
    · apply ENNReal.tsum_le_tsum
      intro i
      rw [lintegral_smul_measure,smul_eq_mul,← ofReal_integral_eq_lintegral_ofReal
        (he i).integrable (ae_of_all _ hp)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (he i).le) (zero_le _)
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg hd hs.summable,hs.tsum_eq,
      ENNReal.ofReal_one,one_mul]
  have hi : Integrable P (mixture d m) := ⟨hP.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  have ht : HasSum (fun i => d i*C) C := by simpa using hs.mul_right C
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (he i).le (hd i))
    (hasSum_mixture hd hi) ht

theorem LaplaceBound.mixture (hd : ∀ i, 0 ≤ d i) (hs : HasSum d 1)
    (he : ∀ i, LaplaceBound (m i) B) : LaplaceBound (Boltzmann.mixture d m) B := by
  intro ξ
  exact mixture_expected hd hs (by fun_prop) (fun _ => (exp_pos _).le) (fun i => he i ξ)

end FengWangKac.Boltzmann
