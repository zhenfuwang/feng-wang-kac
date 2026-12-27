import FengWangKac.BoltzmannMatchingExpense
import FengWangKac.BoltzmannTiltEntropy
import FengWangKac.BoltzmannMatchingEntropy

/-! # The occupation budget under the evolving particle law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt

def chance (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) (i : Fin n) :=
  occupied Finset.univ (edgeWeights (weightedPair n τ Q) X) i

def count (Q : Pair → ℝ) (τ : ℝ) (X : Configuration n) := ∑ i, chance Q τ X i

namespace Law
variable (h : Law f Q)
include h

theorem bulk_meas (τ : ℝ) (I : Finset (Fin n)) : Measurable (bulk Q τ I) := by
  have ht := h.test.meas
  unfold bulk partition edgeWeights weightedPair
  fun_prop

theorem chance_meas (τ : ℝ) (i : Fin n) :
    Measurable (fun X : Configuration n => chance Q τ X i) :=
  ((h.bulk_meas τ Finset.univ).sub (h.bulk_meas τ (Finset.univ.erase i))).div
    (h.bulk_meas τ Finset.univ)

theorem count_meas (τ : ℝ) (n : ℕ) : Measurable (count (n := n) Q τ) :=
  Finset.measurable_fun_sum _ (fun i _ => h.chance_meas τ i)

theorem chance_bounds (hτ : 0 ≤ τ) (X : Configuration n) (i : Fin n) :
    chance Q τ X i ∈ Icc (0:ℝ) 1 :=
  occupied_bounds (fun _ => h.weight_nonneg _ hτ _) _ _

theorem count_nonneg (hτ : 0 ≤ τ) (X : Configuration n) : 0 ≤ count Q τ X :=
  sum_nonneg fun i _ => (h.chance_bounds hτ X i).1

theorem count_exponential (hτ : 0 ≤ τ) (n : ℕ) :
    Expected (law (velocityLaw f) n) (fun X => exp (count Q τ X))
      (exp ((n:ℝ)*(n-1)/2 * (exp 2 * factor n τ))) := by
  letI := velocityLaw_prob h.density
  have hi := h.test.integ ((velocityLaw f).prod (velocityLaw f))
  have he : (∫ p, Q p ∂(velocityLaw f).prod (velocityLaw f)) = 1 :=
    (integral_prod _ hi).trans h.mass
  have hl := partition_bound (Finset.univ : Finset (Fin n))
    (hi.const_mul (exp 2 * factor n τ)) (fun p =>
      mul_nonneg (mul_nonneg (exp_pos _).le (factor_nonneg _ hτ)) (h.nonneg _))
  rw [integral_const_mul,he,mul_one] at hl
  refine hl.mono (h.count_meas τ n).exp (fun _ => (exp_pos _).le) (fun X => ?_)
  refine (occupied_exp Finset.univ
    (w := edgeWeights (weightedPair n τ Q) X) (fun _ => h.weight_nonneg _ hτ _)).trans_eq ?_
  simp only [edgeWeights,weightedPair,mul_assoc]
  rfl

theorem count_bound (hF : EntropyPair F (tensorDensity f)) (hτ : 0 ≤ τ) (ht : τ ≤ 1/2) :
    Expected (ParticleFisher.law F) (count Q τ)
      ((∫ X, entropyDensity F (tensorDensity f) X) + 2 * exp 2 * n * τ) := by
  letI := velocityLaw_prob h.density
  letI := particle_law_probability hF.integrable_left hF.nonneg hF.mass
  obtain ⟨hk,he⟩ := particle_kl hF
  rw [h.density.tensor_law] at hk he
  have hu := h.count_exponential hτ n
  have hi := measure_log_gibbs hk one_pos (h.count_meas τ n) (h.count_nonneg hτ)
    (by simpa only [one_mul] using hu :
      Expected (law (velocityLaw f) n) (fun X => exp (1 * count Q τ X))
        (exp ((n:ℝ)*(n-1)/2 * (exp 2 * factor n τ))))
  rw [div_one,he] at hi
  refine hi.trans (add_le_add le_rfl ?_)
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n:ℝ) := by positivity
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : (1:ℝ)/2 ≤ 1-τ) 2
  rw [factor]
  have hh : 0 < 1-τ := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (n:ℝ)*τ),hτ]

end Law

end Tilt

end Matching

end FengWangKac.Boltzmann
