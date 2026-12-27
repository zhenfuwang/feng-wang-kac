import FengWangKac.BoltzmannTiltSum

/-! # Cancellation of the bounded jump creation term against the clock derivative -/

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

namespace Law
variable (h : Law f Q)
include h

theorem count_test (ht : 0 ≤ τ) (n : ℕ) : Test (count (n := n) Q τ) :=
  Test.sum _ (fun i => h.chance_test ht i)

theorem growth_test (ht : 0 ≤ τ) (n : ℕ) : Test (growth (n := n) Q τ) := by
  have he (X : Configuration n) :
      pairs (birth Q τ X) = ∑ e ∈ edges n, birth Q τ X e.1 e.2 :=
    (edge_sum (fun e => birth Q τ X e.1 e.2)).symm
  unfold growth
  simp_rw [he]
  exact (Test.const _).add ((Test.const _).mul (Test.sum _ fun e => h.birth_test ht e.1 e.2))

theorem expected_count (hF : EntropyPair F (tensorDensity f)) (hτ : τ ∈ Icc (0:ℝ) (1/2)) :
    expectation F (count Q τ) ≤
      (∫ X, entropyDensity F (tensorDensity f) X) + 2 * exp 2 * n * τ := by
  have he := (h.count_bound hF hτ.1 hτ.2).le
  rw [ParticleFisher.integral_law hF.integrable_left hF.nonneg] at he
  simpa only [expectation,mul_comm (F _)] using he

end Law

namespace Approx
variable (h : Approx W L f Q T K)
include h

theorem clock_error (hn : 2 ≤ n) (hτ : τ ∈ Icc (0:ℝ) (1/2))
    (hF : EntropyPair F (tensorDensity f)) (hc : FiniteProduction W F f k)
    (he : ∀ i j, i < j → Integrable (fun X => F X * T (extract i j X))) :
    flux W F f - expectation F (master W (correction Q τ)) -
      speed n L * expectation F (growth Q τ) ≤
      L*(1+4*n*τ) + L*(2*(1+2*K)*expectation F (count Q τ) + expectation F (pairAverage T)) := by
  have hi := hF.integrable_left
  have hb := weighted_test hi (h.growth_test hτ.1 n)
  have hd := weighted_test hi (h.count_test hτ.1 n)
  have ht := (pairAverage_integral (K := T) (F := F) he).1
  have hu : Integrable (fun X => F X * pairs (jumpCost Q T τ K X)) := by
    simp_rw [pairs_mul _ (F _)]
    exact integrable_pairs (H := fun i j X => F X * jumpCost Q T τ K X i j)
      (fun i j hij => h.cost_integrable hi hτ.1 i j (he i j hij))
  let c := L*(1+4*n*τ)
  let a := 2*(1+2*K)
  have h₁ := hb.const_mul (speed n L)
  have h₂ := hi.const_mul c
  have h₃ := hd.const_mul a
  have h₄ := (h₃.add'' ht).const_mul L
  have ho : ∀ᵐ X ∂volume, ((n:ℝ)-1)⁻¹ * L * (F X * pairs (jumpCost Q T τ K X)) ≤
      speed n L * (F X * growth Q τ X) + c * F X +
      L*(a*(F X * count Q τ X) + F X * pairAverage T X) := by
    filter_upwards [hF.nonneg] with X hx
    dsimp [a,c]
    linarith only [mul_le_mul_of_nonneg_left (h.jumpCost_bound hn hτ X) hx]
  have hs := integral_mono_ae (hu.const_mul _) ((h₁.add'' h₂).add'' h₄) ho
  rw [integral_const_mul,integral_add (h₁.add'' h₂) h₄,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add h₃ ht,
    integral_const_mul,hF.mass,mul_one] at hs
  change _ ≤ speed n L * expectation F (growth Q τ) + c +
    L * (a * expectation F (count Q τ) + expectation F (pairAverage T)) at hs
  have hv := (h.sum_test hn hτ hi hF.nonneg hc he).trans hs
  unfold a c at hv
  linarith only [hv]

end Approx

end Tilt

end Matching

end FengWangKac.Boltzmann
