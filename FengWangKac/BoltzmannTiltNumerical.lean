import FengWangKac.BoltzmannTiltPowerBound

/-! # Power counting for the regularized clock likelihood and the small collision drift -/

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

theorem power_variation (hn : Large n) (hb : PowerBound n b₀.betaTwo 1)
    (hk : PowerBound n K 2) (hc : PowerBound n C 196) :
    PowerBound n (variationRate K C b₀) 406 := by
  have h₁ := (power_one n).sum (hn.two.mul hk) hn
  have h₂ : PowerBound n (logCost K C) 202 := by
    exact ((hn.two.mul (hn.two.mul h₁)).mul hc).mono hn (by norm_num)
  exact ((hn.two.mul h₂.square).mul hb).mono hn (by norm_num)

theorem power_action (hn : Large n) (hb : PowerBound n b₀.betaTwo 1)
    (hk : PowerBound n K 2) (hc : PowerBound n C 196)
    (hl : PowerBound n (boundedPrice L B a) 1) (he : PowerBound n (1+2*exp 2) 1) :
    PowerBound n (actionBudget L B a K (scalePow n (-185)) (scalePow n 192) C
      (scalePow n (-796)) b₀) (-180) := by
  have hu := (hl.mul ((power_one n).sum hk hn)).mul (power_self n (-185))
  have hv := (power_self n 192).mul (((power_variation hn hb hk hc).mul he).mul
    (power_self n (-796)))
  exact (hu.sum hv hn).mono hn (by norm_num)

theorem power_high (hn : Large n) (hh : PowerBound n (9*L^2*b₀.betaTwo) 1)
    (hm : PowerBound n M 1) (ha : PowerBound n (a/2/2)⁻¹ 1) :
    PowerBound n (highPrice b₀ L (√(M*n)) (scalePow n (-796)) a) (-308) := by
  have hp := hm.mul hn.nat
  have hs : PowerBound n (highCost b₀ L (√(M*n))) 483 := by
    rw [highCost,sq_sqrt hp.nonneg]
    exact (hh.mul ((power_one n).sum (hn.two.mul hp) hn).root).mono hn (by norm_num)
  have hd := power_self n (-796)
  rw [highPrice,div_eq_mul_inv (_ + _)]
  exact (hs.mul (hn.two.mul ((hd.sum hd hn).mul ha))).mono hn (by norm_num)

theorem power_low (hn : Large n) (hp : PowerBound n B 1)
    (hc : PowerBound n (projectionCost b₀ L C M) 1) :
    PowerBound n (lowPrice n b₀ B L C M (scalePow n (-796))) (-390) := by
  have hd := power_self n (-796)
  have hu := hp.mul (hd.sum hn.reciprocal hn)
  have hv := hc.mul (hn.two.mul hd).root
  exact (hu.sum hv hn).mono hn (by norm_num)

theorem power_small (hn : Large n) (hp : PowerBound n B 1)
    (hc : PowerBound n (projectionCost b₀ L C (2+R^2)) 1)
    (hh : PowerBound n (9*L^2*b₀.betaTwo) 1) (hm : PowerBound n M 1)
    (ha : PowerBound n (a/2/2)⁻¹ 1) :
    PowerBound n (smallPrice n b₀ B L C a M R (scalePow n (-796))) (-307) :=
  ((power_high hn hh hm ha).sum (power_low hn hp hc) hn).mono hn (by norm_num)

end Tilt

end Matching

end FengWangKac.Boltzmann
