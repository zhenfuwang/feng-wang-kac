import FengWangKac.SharpSmoothStability
import FengWangKac.SharpSmoothTransportMoment

/-!
# Stability from a common power bound and the scalar test inequality

The fourth centered moment costs N² h⁸. Taking a square root and
using the test estimate cancels exactly one factor of N.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.Sharp

variable {N : ℕ} {F P : Configuration N → ℝ} {ρ : Velocity → ℝ}
  {p B M C h : ℝ}

def stabilityFactor (M C B : ℝ) := √M * C^2 * B

theorem stability_of_power (hn : 1 ≤ N) (hF : EntropyPair F (tensorDensity ρ))
    (hP : EntropyPair P (tensorDensity ρ)) (he : ExchangeableDensity F)
    (he' : ExchangeableDensity P) (hg : PositiveDensity ρ)
    (hy : ∀ᵐ V ∂volume, 0 < P V) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hi : Integrable (powerDensity P (tensorDensity ρ) p))
    (hm : (∫ V, powerDensity P (tensorDensity ρ) p V) ≤ M)
    (hj : Integrable (fun V => |F V / P V - 1| ^ (4:ℝ) * P V))
    (hc : (∫ V, |F V / P V - 1| ^ (4:ℝ) * P V) ≤ (C * (√(N:ℝ) * h^2)) ^ (4:ℝ))
    (ht : FirstTestEstimate hn P ρ ((1+p)/2) B) :
    let D := fun x => marginalDensity hn F x - marginalDensity hn P x
    let S := fun x => marginalDensity hn P x + tensorDensity ρ x
    Integrable (fun x => D x ^ 2 / S x) ∧
      (∫ x, D x ^ 2 / S x) ≤ stabilityFactor M C B * h^4 := by
  obtain ⟨hu,hv⟩ := mixed_power_bound hF.integrable_left hP.integrable_left
    hP.integrable_right hy hP.pos hi hj
  refine stability (A := √M * C^2) hn hF hP he he' hg hy (by positivity) hB hu ?_ ht
  have hz : 0 ≤ ∫ V, |F V / P V - 1| ^ (4:ℝ) * P V := by
    apply integral_nonneg_of_ae
    filter_upwards [hy] with V hv
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv.le
  apply le_of_sq_le_sq _ (by positivity)
  refine (hv.trans (mul_le_mul hm hc hz hM)).trans_eq ?_
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
    show (4:ℕ) = 2*2 by decide,pow_mul (C * _),mul_pow C,mul_pow (√(N:ℝ)),
    Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [mul_pow,Real.sq_sqrt hM]
  ring

end FengWangKac.Sharp
