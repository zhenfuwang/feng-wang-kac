import FengWangKac.BoltzmannTiltCore
import FengWangKac.BoltzmannMatchingVariation

/-! # A product mollifier for pair likelihoods -/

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
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem kernelPair_int : Integrable kernelPair :=
  SmoothProfile.integrable.mul_prod SmoothProfile.integrable

theorem kernelPair_mass : (∫ p, kernelPair p) = 1 := by
  refine (integral_prod _ kernelPair_int).trans ?_
  simp only [kernelPair,product,integral_const_mul,SmoothProfile.mass,mul_one]

theorem kernelPair_pos (p : Pair) : 0 ≤ kernelPair p :=
  mul_nonneg (SmoothProfile.nonneg _) (SmoothProfile.nonneg _)

theorem kernelPair_cont : Continuous kernelPair :=
  (SmoothProfile.smooth.continuous.comp continuous_fst).mul
    (SmoothProfile.smooth.continuous.comp continuous_snd)

def blur (P : Pair → ℝ) (δ : ℝ) (p : Pair) :=
  ∫ q, kernelPair q * P (p + δ • q)

theorem blur_integrable (ht : Test P) (δ : ℝ) (p : Pair) :
    Integrable (fun q => kernelPair q * P (p + δ • q)) :=
  weighted_test kernelPair_int (ht.comp (by fun_prop))

theorem blur_meas (ht : Test P) (δ : ℝ) : Measurable (blur P δ) := by
  have hu : Measurable (fun p : Pair × Pair => kernelPair p.2 * P (p.1 + δ • p.2)) :=
    (kernelPair_cont.measurable.comp measurable_snd).mul (ht.meas.comp (by fun_prop))
  exact hu.stronglyMeasurable.integral_prod_right'.measurable

theorem blur_upper (ht : Test P) (h : ∀ q : Pair, ‖q‖ ≤ 1 → P (p₀ + δ • q) ≤ B) :
    blur P δ p₀ ≤ B := by
  refine (integral_mono (blur_integrable ht δ p₀) (kernelPair_int.mul_const B)
    (fun q => ?_)).trans_eq ?_
  · by_cases hq : kernelPair q = 0
    · rw [hq,zero_mul,zero_mul]
    have h₀ := Metric.mem_closedBall.mp (kernel_support hq)
    rw [dist_zero_right] at h₀
    exact mul_le_mul_of_nonneg_left (h _ h₀) (kernelPair_pos _)
  rw [integral_mul_const,kernelPair_mass,one_mul]

theorem blur_lower (ht : Test P) (h : ∀ q : Pair, ‖q‖ ≤ 1 → B ≤ P (p₀ + δ • q)) :
    B ≤ blur P δ p₀ := by
  refine le_trans (le_of_eq ?_) (integral_mono (kernelPair_int.mul_const B)
    (blur_integrable ht δ p₀) (fun q => ?_))
  · rw [integral_mul_const,kernelPair_mass,one_mul]
  by_cases hq : kernelPair q = 0
  · rw [hq,zero_mul,zero_mul]
  have h₀ := Metric.mem_closedBall.mp (kernel_support hq)
  rw [dist_zero_right] at h₀
  exact mul_le_mul_of_nonneg_left (h _ h₀) (kernelPair_pos _)

end Tilt

end Matching

end FengWangKac.Boltzmann
