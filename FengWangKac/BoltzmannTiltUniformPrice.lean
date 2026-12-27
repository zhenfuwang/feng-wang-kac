import FengWangKac.BoltzmannTiltUniformTime

/-! # The sixth power of the velocity radius leaves a cubic logarithmic entropy cost -/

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

def mixtureConstant (c C a A a₀ L : ℝ) :=
  8 + Boltzmann.tailError (c/2) C a A + Dimer.momentCost (2*L) * (1+4/a₀)^3

theorem mixtureConstant_pos (hg : TwoGaussians g (c/2) C a A) (ha₀ : 0 < a₀)
    (hL : 0 ≤ L) : 0 < mixtureConstant c C a A a₀ L := by
  have h₁ := hg.tailError_pos
  have h₂ := Dimer.momentCost_pos (mul_nonneg two_pos.le hL)
  unfold mixtureConstant
  positivity

theorem normalized_price (hn : Large n)
    (h₁ : PowerBound n M (-307)) (h₂ : PowerBound n D (-180)) (ht : PowerBound n t (-800)) :
    2*(2*(n:ℝ)⁻¹ + (M+D)*t + scalePow n (-796)/scalePow n 192) ≤ 8*(n:ℝ)⁻¹ := by
  have hu := ((h₁.sum h₂ hn).mul ht).at_most_inv hn (by norm_num)
  have he := ((power_self n (-796)).divide 192).at_most_inv hn (by norm_num)
  linarith only [hu,he]

theorem Regime.price
    (h : Regime n b₀ B₀ L₀ C₀ a (logRadius a₀ n) L B B₁)
    (ht : PowerBound n t (-800)) (hk : PowerBound n K 2) (hc : PowerBound n C 196)
    (hr : 0 < a₀) (hg : TwoGaussians g (c/2) C₀ a A) (L₁ : ℝ) :
    sectorPrice n b₀ B₀ L₀ C₀ a (logRadius a₀ n) L B K (scalePow n (-185)) (scalePow n 192)
      C (scalePow n (-796)) t L₁ + Boltzmann.tailError (c/2) C₀ a A * (n:ℝ)⁻¹ ≤
      mixtureConstant c C₀ a A a₀ L₁ * shortFactor n := by
  have hn := h.large
  have h₁ := power_small hn h.centered h.projection h.high h.level h.inverse
  have h₂ := power_action hn h.angle hk hc h.bulk h.count
  have hu := normalized_price hn h₁ h₂ ht
  have hv := mul_le_mul_of_nonneg_left (population_le hn.one)
    (show 0 ≤ 8 + Boltzmann.tailError (c/2) C₀ a A from
      add_nonneg (by norm_num) hg.tailError_pos.le)
  rw [sectorPrice,radius_six hr hn.one,mixtureConstant]
  unfold shortFactor at hv ⊢
  linarith only [hu,hv]

end Tilt

end Matching

end FengWangKac.Boltzmann
