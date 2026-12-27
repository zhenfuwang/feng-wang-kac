import FengWangKac.BoltzmannTiltAction
import FengWangKac.MarginalProbability
import FengWangKac.NormalizedMarginal

/-! # Marginal testing of a bounded centered projection by normalized entropy -/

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

theorem single_test (U : Velocity → ℝ) (f : Velocity → ℝ) :
    (∫ X : Configuration 1, U (X 0) * tensorDensity f X) = ∫ x, U x * f x := by
  have he : (fun X : Configuration 1 => U (X 0) * tensorDensity f X) =
      (tensorDensity (fun x => U x * f x) : Configuration 1 → ℝ) := by
    funext X
    simp [tensorDensity]
  rw [he,integral_tensorDensity,pow_one]

theorem read_marginal (hs : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 1 ≤ n) (k : Fin n) (hm : Measurable g) (hB : 0 < B) (hb : ∀ v, |g v| ≤ B) :
    marginalMean F k g =
      ∫ X : Configuration 1, g (X 0) * marginalDensity hn F X := by
  let ι : Fin 1 ↪ Fin n := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim _ _⟩
  have he := hs.all_marginals hF hf hn ι (fun X => B⁻¹ * g (X 0))
    (measurable_const.mul (hm.comp (measurable_pi_apply 0))) (fun X => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB,mul_one]
      exact hb _)
  change (∫ X, B⁻¹ * g (X k) * F X) = ∫ X, B⁻¹ * g (X 0) * marginalDensity hn F X at he
  simp only [mul_assoc,integral_const_mul] at he
  have hh := mul_left_cancel₀ (inv_ne_zero hB.ne') he
  simp only [marginalMean,mul_comm (F _) (g _)]
  exact hh

theorem marginal_test_bound (hs : ExchangeableDensity F)
    (hF : EntropyPair F (tensorDensity f)) (hf : PositiveDensity f)
    (hn : 2 ≤ n) (k : Fin n) (hm : Measurable g) (hB : 0 < B) (hb : ∀ v, |g v| ≤ B)
    (hz : (∫ x, g x * f x) = 0) (hh : normalizedEntropy F (tensorDensity f) ≤ d) :
    marginalMean F k g ≤ B * √(2*d) := by
  have hn' : 1 ≤ n := by omega
  have hp := hF.marginal hf hn'
  have hi := bounded_observation hp.integrable_left hp.integrable_right
    (φ := fun X => g (X 0)) (hm.comp (measurable_pi_apply 0))
    (B := B) (fun X => (Real.norm_eq_abs _).trans_le (hb _))
  rw [single_test,hz,sub_zero,← read_marginal hs hF hf hn' k hm hB hb] at hi
  refine (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left ?_ hB.le))
  refine (hs.sharp_pinsker hF hf one_pos hn').trans (sqrt_le_sqrt ?_)
  rw [Nat.cast_one,mul_one]
  exact mul_le_mul_of_nonneg_left hh two_pos.le

end Tilt

end Matching

end FengWangKac.Boltzmann
