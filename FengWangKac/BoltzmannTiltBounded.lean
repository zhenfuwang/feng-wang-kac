import FengWangKac.BoltzmannTiltPairTail

/-! # Uniform estimate for the bounded collisions in the matching entropy comparison -/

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

def boundedPrice (L B a : ℝ) :=
  L * (6 + 4*(1+2*exp 2) + 4*B/(a/2/2))

theorem boundedPrice_nonneg (hL : 0 ≤ L) (hB : 0 ≤ B) (ha : 0 < a) :
    0 ≤ boundedPrice L B a := by unfold boundedPrice; positivity

theorem budget_algebra {H U : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (ha : 0 < a) (hK : 0 ≤ K)
    (hd : 1 ≤ n*d) (hh : H ≤ n*d) (ht : τ ≤ d) (he : ε ≤ d) (hu : U ≤ d) :
    L*(1+4*n*τ) + L*(2*(1+2*K)*(H + 2*exp 2*n*τ) +
      (n*ε/2 + B*(2*((H+n*U)/(a/2/2))))) ≤ boundedPrice L B a * (1+K) * n*d := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have ht' := mul_le_mul_of_nonneg_left ht hn
  have hc : H + 2*exp 2*n*τ ≤ (1+2*exp 2)*(n*d) := by
    linarith only [hh,mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*exp 2)]
  have h₁ : 2*(1+2*K)*(H+2*exp 2*n*τ) ≤ 4*(1+K)*((1+2*exp 2)*(n*d)) := by
    have hd' := zero_le_one.trans hd
    exact mul_le_mul_of_nonneg_left hc (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₂ : H + n*U ≤ 2*(n*d) := by linarith only [hh,mul_le_mul_of_nonneg_left hu hn]
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ a/2/2))
      (by norm_num : (0:ℝ) ≤ 2)) hB
  have hk : 0 ≤ K*(n*d) := mul_nonneg hK (zero_le_one.trans hd)
  have h₄ := mul_nonneg (div_nonneg hB (by positivity : (0:ℝ) ≤ a/2/2)) hk
  rw [← mul_add,boundedPrice,mul_assoc L,mul_assoc L,mul_assoc L]
  refine mul_le_mul_of_nonneg_left ?_ hL
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₁,h₃,h₄,ht',hd,hk,mul_le_mul_of_nonneg_left he hn]

theorem Approx.bounded_collisions (h : Approx W L f Q (tailError R B ε) K)
    (hg : TwoGaussians f c C a A) (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hF : EntropyPair F (tensorDensity f)) (hc : FiniteProduction W F f k)
    (hB : 0 ≤ B) (hd : 1 ≤ n*d)
    (hh : (∫ X, entropyDensity F (tensorDensity f) X) ≤ n*d)
    (ht : τ ≤ d) (he : ε ≤ d) (hu : tailBudget R C a ≤ d) :
    flux W F f - expectation F (master W (correction Q τ)) -
      speed n L * expectation F (growth Q τ) ≤ boundedPrice L B a * (1+K) * n*d := by
  have hL := h.clock.positive.le
  have hK := h.cost
  refine (h.clock_error hn hτ hF hc (fun i j _ =>
    error_integrable h.density hg hF R B ε i j)).trans ?_
  refine le_trans ?_ (budget_algebra hL hB hg.decay hK hd hh ht he hu)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h.expected_count hF hτ) (by positivity))
    (error_expected h.density hg hF hn R ε hB)) hL)

end Tilt

end Matching

end FengWangKac.Boltzmann
