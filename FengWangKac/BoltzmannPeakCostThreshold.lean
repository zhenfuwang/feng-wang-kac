import FengWangKac.BoltzmannPeakAbsolutePower
import FengWangKac.BoltzmannSharpPeakEndpoint

/-! # An integral threshold using only almost everywhere regularity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Exposure
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}

theorem threshold (hp : 0 < p) (hq : p < q) (hst : s < t)
    (hc : IntervalIntegrable B₀ volume s t)
    (he : ∀ᵐ r ∂volume.restrict (Icc s t), 0 < F r ∧ (F r)^(-p) ≤ D ∧ B₀ r = (F r)^(q-p))
    (hi : p/2 * (∫ r in s..t, B₀ r) ≤ D) :
    min 1 (p/2) * (t-s)^(p/q) ≤ D := by
  have h := sub_pos.mpr hst
  have hq' := hp.trans hq
  let X := (t-s)^(-1/q)
  have hx : 0 < X := by unfold X; positivity
  have ha : X^(-p) = (t-s)^(p/q) := by
    unfold X
    rw [← Real.rpow_mul h.le,show -1/q * -p = p/q by ring]
  have hb : (t-s)*X^(q-p) = (t-s)^(p/q) := by
    unfold X
    rw [← Real.rpow_mul h.le,show p/q = 1 + -1/q*(q-p) by field_simp; ring,
      Real.rpow_add h,Real.rpow_one]
  rcases le_total (X^(-p)) D with hl|hl
  · rw [ha] at hl
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans hl
  have hh : (∫ _r in s..t, X^(q-p)) ≤ ∫ r in s..t, B₀ r := by
    refine intervalIntegral.integral_mono_ae_restrict hst.le intervalIntegrable_const hc ?_
    filter_upwards [he] with r hr
    rw [hr.2.2]
    refine Real.rpow_le_rpow hx.le ?_ (sub_nonneg.mpr hq.le)
    exact (Real.rpow_le_rpow_iff_of_neg hr.1 hx (neg_neg_of_pos hp)).mp
      (hr.2.1.trans hl)
  rw [intervalIntegral.integral_const,smul_eq_mul,hb] at hh
  exact (mul_le_mul (min_le_right _ _) hh (by positivity) (half_pos hp).le).trans hi

end SharpPeak.Physical.Exposure
end FengWangKac.Boltzmann.Continuation.Partial
