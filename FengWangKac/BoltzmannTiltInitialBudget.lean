import FengWangKac.BoltzmannTiltLowMoment
import FengWangKac.BoltzmannTiltSmallFlux
import FengWangKac.BoltzmannTiltAction

/-! # The conditioned product has a short entropy budget independent of the cutoff -/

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

def startPrice (b : Angular) (L C a : ℝ) :=
  4*(36*L^2*b.betaTwo)*(2*shortMomentBound C a + 4)*exp (shortExponent L b.betaTwo)

theorem startPrice_nonneg (b : Angular) (L : ℝ) (hC : 0 ≤ C) (a : ℝ) :
    0 ≤ startPrice b L C a := by
  have hb := b.second_pos
  have hc := linearMoment_nonneg hC a
  unfold startPrice shortMomentBound
  positivity

theorem initial_budget (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hγ : VerySoft γ)
    (b : Angular) (ht : 0 ≤ t) :
    let x := hf.datum.low n
    let H := normalizedEntropy x (tensorDensity f)
    2*H + 4*(36*L^2*b.betaTwo)*(momentAverage γ x + 2*H)*
      exp (shortExponent L b.betaTwo)*t ≤ 4*(n:ℝ)⁻¹ + startPrice b L C a * t := by
  intro x H
  have hh : 2*H ≤ 4*(n:ℝ)⁻¹ := by
    have he : H ≤ 2*exp (-2*(n:ℝ)) := hf.datum.low_initial hf.density hn
    linarith only [he,tail_exp_inv (show 0 < n by omega)]
  have hh' : 2*H ≤ 4 := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [hh,inv_le_one_of_one_le₀ hn']
  have hb := b.second_pos
  exact add_le_add hh (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (low_moment hf hγ hn) hh') (by positivity))
    (exp_pos _).le) ht)

end Tilt

end Matching

end FengWangKac.Boltzmann
