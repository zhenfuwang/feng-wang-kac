import FengWangKac.BoltzmannTiltRegime

/-! # The clock, occupations and entropy budget on every shrinking observation interval -/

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

theorem PowerBound.at_most_one (h : PowerBound n t p) (hn : Large n) (hp : p ≤ 0) :
    t ≤ 1 := (h.mono hn hp).le.trans_eq (scalePow_zero n)

theorem PowerBound.at_most_half (h : PowerBound n t p) (hn : Large n) (hp : p ≤ -1) :
    t ≤ 1/2 := by
  have he := (hn.two.mul h).at_most_one hn (by linarith only [hp])
  linarith only [he]

theorem PowerBound.at_most_inv (h : PowerBound n t p) (hn : Large n) (hp : p ≤ -960) :
    t ≤ (n:ℝ)⁻¹ := (h.mono hn hp).le.trans_eq (scalePow_reciprocal hn.one)

theorem Large.power_time (hn : Large n) (ht : t ∈ Icc (0:ℝ) ((n:ℝ)^((-5:ℝ)/6))) :
    PowerBound n t (-800) := ⟨ht.1,ht.2.trans_eq (scalePow_time hn.one).symm⟩

theorem Large.budget_one (hn : Large n) :
    1 ≤ n*scalePow n (-185) := by
  rw [← scalePow_population hn.one,scalePow_mul]
  exact scalePow_one hn.one (by norm_num)

namespace Regime
variable (h : Regime n b₀ B₀ L₀ C₀ a R L B B₁)
include h

theorem clock (ht : PowerBound n t (-800)) :
    PowerBound n (speed n L*t) (-799) := by
  obtain ⟨h₁,h₂,_⟩ := speed_bound h.large.population
    (by linarith only [h.intensity.nonneg] : 0 ≤ L)
  exact ((h.intensity.lower h₁ h₂).mul ht).mono h.large (by norm_num)

theorem clock_window (ht : PowerBound n t (-800)) : Window n L t :=
  ⟨ht.nonneg,(speed_bound h.large.population (by linarith only [h.intensity.nonneg] : 0 ≤ L)).1,
    (h.clock ht).at_most_half h.large (by norm_num)⟩

theorem clock_tail (ht : PowerBound n t (-800)) :
    8*(speed n L*t)*B₁ ≤ 1 := by
  rw [mul_right_comm]
  exact (h.tail.mul (h.clock ht)).at_most_one h.large (by norm_num)

theorem initial (ht : PowerBound n t (-800)) :
    4*(n:ℝ)⁻¹ + startPrice b₀ L₀ C₀ a * t ≤ scalePow n (-796) :=
  (((h.large.four.mul h.large.reciprocal).sum (h.thermal.mul ht) h.large).mono h.large
    (by norm_num : (1:ℝ)+max (1 + -960) (1 + -800) ≤ -796)).le

end Regime

end Tilt

end Matching

end FengWangKac.Boltzmann
