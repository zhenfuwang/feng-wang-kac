import FengWangKac.BoltzmannLogPeakProfile
import FengWangKac.BoltzmannHSEnHardy
import FengWangKac.BoltzmannHSEcrBackward

/-! # Dyadic summation at the length determined by the local score -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

open Fisher.Clipped

def bandWeight (p s : ℝ) (n : ℕ) :=
  LogPeak.profile (increasing 1) (decreasing 1 (2*p-1)) ((s/slack p)^(2*p-1)) n

def price (p : ℝ) := LogPeak.cost (increasing 1) (decreasing 1 (2*p-1))/slack p

theorem price_pos (hp : 1 < p) (hu : 2*p < 3) : 0 < price p :=
  div_pos (LogPeak.cost_pos (increasing_gt one_pos)
    (decreasing_mem (show 1 < 2*p-1 by linarith)).2) (slack_pos hu)

theorem sum_envelope (hp : 1 < p) (hu : 2*p < 3) (hs : 0 ≤ s) (n : ℕ) :
    ∑ i ∈ Finset.range n, bandWeight p s i ≤ price p*s := by
  have hw := slack_pos hu
  have hh : 1 < 2*p-1 := by linarith
  have hx := increasing_gt one_pos
  have hy := decreasing_mem hh
  have he : ∀ i, bandWeight p s i ≤ s/slack p := by
    intro i
    rcases hs.eq_or_lt with e|e
    · rw [← e,bandWeight,LogPeak.profile,zero_div]
      exact min_le_of_right_le (by rw [Real.zero_rpow (by linarith : 2*p-1 ≠ 0),zero_mul])
    simpa only [Real.rpow_one] using profile_le one_pos hh (div_pos e hw) i
  have h₀ := LogPeak.sum_bound hx hy (by positivity : 0 ≤ (s/slack p)^(2*p-1))
    (div_nonneg hs hw.le) he n
  exact (h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (cost_pos hx hy.2).le)).trans_eq
    (by unfold price; ring)

theorem kernel_up (hp : 1 < p) (hr : 0 < r) (v : Velocity) :
    Clipped.inverse p r v ≤ (max r ‖v‖)^(-(2*p)) := by
  have hx := hr.trans_le (le_max_left r ‖v‖)
  have he : (max r ‖v‖)^2 ≤ Clipped.radius r v := by
    unfold Clipped.radius
    rcases max_choice r ‖v‖ with he|he <;> rw [he] <;> nlinarith
  rw [show -(2*p) = 2*(-p) by ring,Real.rpow_mul hx.le,Real.rpow_two]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) he (by linarith)

theorem kernel_down (hp : 1 < p) (hr : 0 < r) (v : Velocity) :
    (max r ‖v‖)^(-(2*p)) ≤ 2^p * Clipped.inverse p r v := by
  have hx := hr.trans_le (le_max_left r ‖v‖)
  have he : Clipped.radius r v ≤ 2*(max r ‖v‖)^2 := by
    unfold Clipped.radius
    linarith only [pow_le_pow_left₀ hr.le (le_max_left r ‖v‖) 2,
      pow_le_pow_left₀ (norm_nonneg v) (le_max_right r ‖v‖) 2]
  have hh := Real.rpow_le_rpow_of_nonpos (Clipped.radius_pos hr v) he
    (by linarith : -p ≤ 0)
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_two,← Real.rpow_mul hx.le,
    show 2*(-p) = -(2*p) by ring,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^p)).mp hh

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
