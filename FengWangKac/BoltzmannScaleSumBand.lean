import FengWangKac.BoltzmannAccumulatedGlobal
import FengWangKac.BoltzmannPeakSeriesPointwise
import FengWangKac.BoltzmannWeightedCapHardy
import FengWangKac.BoltzmannScorePowerTime

/-! # Summing the scale errors with the extra angular power -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

def factorAt (p ν₀ s : ℝ) (i : ℕ) :=
  LogPeak.profile (increasing (1+ν₀)) (decreasing (1+ν₀) (2*p-1)) ((s/slack p)^(2*p-1)) i

def price (p ν₀ : ℝ) :=
  LogPeak.cost (increasing (1+ν₀)) (decreasing (1+ν₀) (2*p-1))/slack p^(1+ν₀)

theorem price_pos (hn : 0 < ν₀) (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) : 0 < price p ν₀ :=
  div_pos (LogPeak.cost_pos (increasing_gt (by positivity))
    (decreasing_mem (by linarith)).2) (Real.rpow_pos_of_pos (slack_pos hu) _)

theorem band_eq (p ν₀ s : ℝ) (i : ℕ) :
    dy i^(-ν₀) * PeakSeries.bandWeight p s i = factorAt p ν₀ s i := by
  have hr := radius_pos i
  unfold PeakSeries.bandWeight factorAt LogPeak.profile
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hr.le _),← radius_inc,← radius_dec,
    ← radius_inc,← radius_dec,← Real.rpow_neg hr.le,← Real.rpow_neg hr.le,
    ← Real.rpow_add hr,mul_left_comm (dy i^(-ν₀)),← Real.rpow_add hr]
  ring_nf

theorem band_nn (hu : 2*p < 3) (hs : 0 ≤ s) (ν₀ : ℝ) (i : ℕ) :
    0 ≤ factorAt p ν₀ s i := by
  have h := slack_pos hu
  unfold factorAt LogPeak.profile increasing decreasing
  exact le_min (by positivity) (by positivity)

theorem sum_band (hn : 0 < ν₀) (hp : 2+ν₀ < 2*p) (hu : 2*p < 3)
    (hs : 0 ≤ s) (n : ℕ) :
    (∑ i ∈ Finset.range n, factorAt p ν₀ s i) ≤ price p ν₀ * s^(1+ν₀) := by
  have hw := slack_pos hu
  have hh : 1+ν₀ < 2*p-1 := by linarith
  have hx := increasing_gt (by positivity : 0 < 1+ν₀)
  have hy := decreasing_mem hh
  have he : ∀ i, factorAt p ν₀ s i ≤ (s/slack p)^(1+ν₀) := by
    intro i
    rcases hs.eq_or_lt with e|e
    · rw [← e,factorAt,LogPeak.profile,zero_div]
      exact min_le_of_right_le (by rw [Real.zero_rpow (by linarith : 2*p-1 ≠ 0),zero_mul,
        Real.zero_rpow (by positivity : 1+ν₀ ≠ 0)])
    exact profile_le (by positivity) hh (div_pos e hw) i
  have h₀ := LogPeak.sum_bound hx hy (by positivity : 0 ≤ (s/slack p)^(2*p-1))
    (by positivity) he n
  exact (h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (LogPeak.cost_pos hx hy.2).le)).trans_eq
    (by unfold price;rw [Real.div_rpow hs hw.le]; ring)

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
