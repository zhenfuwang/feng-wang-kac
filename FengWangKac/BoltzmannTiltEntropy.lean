import FengWangKac.BoltzmannTiltSecondMoment

/-! # Entropy comparison through an unnormalized intermediate density -/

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

theorem entropy_bridge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (K : ℝ) :
    a * log (a / c) ≤ 2 * (a * log (a / b)) + (K-1) * a + exp (-K) * (b^2/c) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simp only [zero_mul,mul_zero,add_zero,zero_add]
    positivity
  have he := mul_le_mul_of_nonneg_left
    (add_one_le_exp (-K + log (b^2 / c / a))) h.le
  rw [exp_add,exp_log (by positivity),mul_left_comm, mul_div_cancel₀ _ h.ne',
    log_div (by positivity) h.ne',log_div (by positivity) hc.ne',log_pow,Nat.cast_ofNat] at he
  rw [log_div h.ne' hb.ne',log_div h.ne' hc.ne']
  linarith only [he]

theorem unnormalized_bridge (hF : EntropyPair F G)
    {U : Configuration n → ℝ} (hu : ∀ X, 0 < U X)
    (hi : Integrable (entropyDensity F U))
    (he : Integrable (fun X => U X ^ 2 / G X))
    (hm : (∫ X, U X ^ 2 / G X) ≤ exp K) :
    (∫ X, entropyDensity F G X) ≤ 2 * (∫ X, entropyDensity F U X) + K := by
  have ht := hi.const_mul 2
  have hk := hF.integrable_left.const_mul (K-1)
  have hh := he.const_mul (exp (-K))
  refine (integral_mono_ae hF.integrable ((ht.add'' hk).add'' hh) ?_).trans ?_
  · filter_upwards [hF.nonneg,hF.pos] with X hx hg
    exact entropy_bridge hx (hu X) hg K
  rw [integral_add (ht.add'' hk) hh,integral_add ht hk,integral_const_mul,
    integral_const_mul,integral_const_mul,hF.mass]
  have hb := mul_le_mul_of_nonneg_left hm (exp_pos (-K)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hb
  linarith only [hb]

theorem Law.entropy_mixture (h : Law f Q) (hτ : τ ∈ Ico (0:ℝ) 1)
    (hc : Controlled Q R L B) (ht : τ ≤ 1/2) (hb : 8*τ*B ≤ 1)
    (hN : 0 < n) (hl : Dimer.level n ≤ R^2)
    (hF : EntropyPair F (tensorDensity (mixture f Q τ)))
    (hi : Integrable (entropyDensity F (Tilt.density f Q τ))) :
    (∫ X, entropyDensity F (tensorDensity (mixture f Q τ)) X) ≤
      2 * (∫ X, entropyDensity F (Tilt.density f Q τ) X) + Dimer.momentCost (2*L) * R^6 :=
  unnormalized_bridge hF (h.density_pos hτ) hi (h.integrable_quotient hτ n)
    (h.second_moment hτ hc ht hb hN hl)

end Tilt

end Matching

end FengWangKac.Boltzmann
