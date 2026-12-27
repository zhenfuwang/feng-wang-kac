import FengWangKac.BoltzmannTiltRenyiError

/-! # Transfer a product entropy estimate to a target with a Gaussian lower bound -/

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

def switchPrice (c C a A M : ℝ) :=
  (12*M + comparisonMoment c C a (65*order a A)) / order a A

theorem switchPrice_nonneg (ha : 0 < a) (hA : 0 < A) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    0 ≤ switchPrice c C a A M :=
  div_nonneg (add_nonneg (mul_nonneg (by norm_num) hM) (comparisonMoment_nonneg hC _ _ _))
    (order_pos ha hA).le

theorem GaussianComparison.transfer (h : GaussianComparison f g c C a A)
    (he : ReferenceError f g s d) (hn : 2 ≤ n) (hK : 1 ≤ K) (hk : (n:ℝ) ≤ K^64)
    (hm : K*(s^2+d) ≤ M*(n:ℝ)⁻¹) (hF : EntropyPair F (tensorDensity f)) :
    EntropyPair F (tensorDensity g) ∧ normalizedEntropy F (tensorDensity g) ≤
      (1+1/order a A) * normalizedEntropy F (tensorDensity f) + switchPrice c C a A M*(n:ℝ)⁻¹ := by
  have hn' : 0 < n := by omega
  have hr := order_pos h.decay h.exponent
  obtain ⟨hi,hu⟩ := h.divergence he (Nat.cast_pos.mpr hn') hK hk
  have ht := entropy_change_of_reference hn' hr h.source h.target hi hF
  refine ⟨ht.1,ht.2.trans (add_le_add le_rfl (hu.trans ?_))⟩
  unfold switchPrice
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hm]) hr.le

theorem ReferenceError.perturb (h : ReferenceError f g s d) (hs : 0 ≤ s)
    (hu : Integrable (fun v => u v - f v)) (hb : (∫ v, |u v - f v|) ≤ B) :
    ReferenceError u g s (d+(1+s)*B) := by
  obtain ⟨E,hi,hd,he⟩ := h
  refine ⟨fun v => E v + (1+s)*|u v-f v|,hi.add'' (hu.abs.const_mul _),?_,?_⟩
  · rw [integral_add hi (hu.abs.const_mul _),integral_const_mul]
    exact add_le_add hd (mul_le_mul_of_nonneg_left hb (by positivity))
  filter_upwards [he] with v hv
  refine ⟨add_nonneg hv.1 (by positivity), (abs_sub_le (u v) (f v) (g v)).trans ?_⟩
  linarith only [hv.2,mul_le_mul_of_nonneg_left (neg_le_abs (u v - f v)) hs]

end Tilt

end Matching

end FengWangKac.Boltzmann
