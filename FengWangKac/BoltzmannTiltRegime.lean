import FengWangKac.BoltzmannTiltRadius

/-! # Uniform numerical conditions for the shrinking comparison window -/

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

structure Regime (n : ℕ) (b : Angular) (P L₀ C₀ a R L B B₁ : ℝ) : Prop where
  large : Large n
  intensity : PowerBound n (2*L) 1
  tail : PowerBound n (8*B₁) 1
  thermal : PowerBound n (startPrice b L₀ C₀ a) 1
  bulk : PowerBound n (boundedPrice L B a) 1
  angle : PowerBound n b.betaTwo 1
  count : PowerBound n (1+2*exp 2) 1
  centered : PowerBound n P 1
  projection : PowerBound n (projectionCost b L₀ C₀ (2+R^2)) 1
  high : PowerBound n (9*L₀^2*b.betaTwo) 1
  level : PowerBound n (tailLevel C₀ a) 1
  inverse : PowerBound n (a/2/2)⁻¹ 1
  radius : Dimer.level n ≤ R^2
  budget : tailBudget R C₀ a ≤ scalePow n (-796)

theorem regime_eventually (b : Angular) (hP : 0 ≤ B₀) (hl : 0 ≤ L₀) (hC : 0 < C₀)
    (ha : 0 < a) (hL : 0 ≤ L) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁)
    (hr : 0 < a₀) (hr' : a₀ ≤ 1) (hr'' : a₀ ≤ a/2) :
    ∀ᶠ n in atTop, Regime n b B₀ L₀ C₀ a (logRadius a₀ n) L B B₁ := by
  have hb := b.second_pos
  filter_upwards [eventually_large,power_constant (mul_nonneg two_pos.le hL),
    power_constant (by positivity : 0 ≤ 8*B₁),power_constant (startPrice_nonneg b L₀ hC.le a),
    power_constant (boundedPrice_nonneg hL hB ha),power_constant hb.le,
    power_constant (by positivity : 0 ≤ 1+2*exp 2),power_constant hP,
    projection_subpower b hl hC.le hr 1 one_pos,
    power_constant (by positivity : 0 ≤ 9*L₀^2*b.betaTwo),
    power_constant (tailLevel_pos hC ha).le,power_constant (by positivity : 0 ≤ (a/2/2)⁻¹),
    radius_tail hr hr'' hC.le] with n hn h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  exact ⟨hn,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,level_radius hn.one hr hr',h₁₂⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
