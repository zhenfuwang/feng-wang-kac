import FengWangKac.BoltzmannHSEoModerate
import FengWangKac.BoltzmannUniformScoreEndpoint

/-! # Endpoint mass estimates with a velocity weight at the center -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {H I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}

theorem mass (hf : PositiveDensity f) (hc : Continuous f) (hr : 0 < r)
    (he : Expected volume (Nested.Endpoint.Polynomial.potential j f v α) J)
    (hα : 0 < α) (hY : 0 ≤ Y) (hw : ∀ w ∈ closedBall v r, Y ≤ (2*bracket w)^j) :
    Y * Morrey.mass v r f ≤ (2^j*J)*r^α := by
  have hu : ∀ᵐ w : Velocity ∂volume, w ≠ v := by
    rw [ae_iff]
    simp
  have hx := he.scale (show 0 ≤ 2^j*r^α by positivity)
  rw [Morrey.mass,← integral_const_mul,show (2:ℝ)^j*J*r^α = 2^j*r^α*J by ring]
  refine (hx.mono_ae (P := fun w => Y*Morrey.localPart v r f w)
    (measurable_const.mul (Morrey.local_measurable hc v r))
    (Eventually.of_forall fun w => mul_nonneg hY (Morrey.local_nonneg hf v r w))
    (hu.mono fun w hn => ?_)).le
  dsimp only
  have hw' := hf.pos w
  have hb := bracket_pos w
  have hd : 0 < ‖w-v‖ := norm_sub_pos_iff.mpr hn
  unfold Morrey.localPart Nested.Endpoint.Polynomial.potential
  by_cases hh : w ∈ closedBall v r
  · rw [indicator_of_mem hh]
    have ht := hw w hh
    rw [mem_closedBall,dist_eq_norm] at hh
    have ha : 1 ≤ r^α*‖w-v‖^(-α) := by
      rw [Real.rpow_neg hd.le,← div_eq_mul_inv,one_le_div (by positivity)]
      exact Real.rpow_le_rpow hd.le hh hα.le
    refine (mul_le_mul_of_nonneg_right ht hw'.le).trans
      ((le_mul_of_one_le_right (by positivity) ha).trans_eq ?_)
    rw [mul_pow]
    ring
  rw [indicator_of_notMem hh,mul_zero]
  positivity

theorem mass_pair (hf : PositiveDensity f) (hc : Continuous f)
    (he : Expected volume (Nested.Endpoint.Polynomial.potential j f v α) J)
    (hα : 0 < α) :
    (∀ r, 0 < r → Morrey.mass v r f ≤ (2^j*J)*r^α) ∧
    (∀ r, 0 < r → r ≤ 1 → bracket v^j * Morrey.mass v r f ≤ (2^j*J)*r^α) := by
  constructor
  · intro r hr
    rw [← one_mul (Morrey.mass v r f)]
    exact mass hf hc hr he hα zero_le_one (fun w _ =>
      one_le_pow₀ (by linarith [bracket_ge_one w]))
  intro r hr hr'
  refine mass hf hc hr he hα (pow_nonneg (bracket_pos v).le _) (fun w hw =>
    pow_le_pow_left₀ (bracket_pos v).le ?_ _)
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  linarith only [bracket_le_dist_add v w,hw,hr',bracket_ge_one w]

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
