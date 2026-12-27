import FengWangKac.BoltzmannTiltNoncutoff

/-! # The final product comparison at the observation time -/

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

def shortFactor (n : ℕ) := (1+log (n:ℝ))^3 * (n:ℝ)⁻¹

def switchConstant (c C a A M B : ℝ) :=
  (1+1/order a A)*B + switchPrice c C a A M

theorem population_le (hn : 1 ≤ n) : (n:ℝ)⁻¹ ≤ shortFactor n :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_add_of_nonneg_right
    (log_nonneg (by exact_mod_cast hn))))

theorem shortFactor_pos (hn : 1 ≤ n) : 0 < shortFactor n :=
  lt_of_lt_of_le (inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))) (population_le hn)

theorem switchConstant_pos (hc : 0 < C) (ha : 0 < a) (hA : 0 < A)
    (hM : 0 ≤ M) (hB : 0 < B) : 0 < switchConstant c C a A M B :=
  add_pos_of_pos_of_nonneg (mul_pos (add_pos one_pos (one_div_pos.mpr (order_pos ha hA))) hB)
    (switchPrice_nonneg ha hA hc.le hM)

theorem switch_reference (h : GaussianComparison f g c C a A)
    (he : ReferenceError f g s d) (hn : 2 ≤ n) (hK : 1 ≤ K) (hk : (n:ℝ) ≤ K^64)
    (hM : 0 ≤ M) (hm : K*(s^2+d) ≤ M*(n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f))
    (hh : normalizedEntropy F (tensorDensity f) ≤ B * shortFactor n) :
    EntropyPair F (tensorDensity g) ∧ normalizedEntropy F (tensorDensity g) ≤
      switchConstant c C a A M B * shortFactor n := by
  have ht := h.transfer he hn hK hk hm hF
  have hr := order_pos h.decay h.exponent
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [switchConstant,add_mul _ _ (shortFactor _),mul_assoc (1+_) B]
  exact add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
    (mul_le_mul_of_nonneg_left (population_le (by omega))
      (switchPrice_nonneg h.decay h.exponent h.upper_pos.le hM))

end Tilt

end Matching

end FengWangKac.Boltzmann
