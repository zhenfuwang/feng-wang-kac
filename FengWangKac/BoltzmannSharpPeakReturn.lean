import FengWangKac.BoltzmannSharpPeakBand

/-! # The weighted endpoint estimate pays for large recoil -/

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
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}

def fee (R U P : ℝ) := 64*R*U^3*P

theorem fee_pos (hR : 0 < R) (hU : 0 < U) (hP : 0 < P) : 0 < fee R U P := by
  unfold fee
  positivity

/-- If the small-mass test in the angular band fails, the weighted
endpoint cost already controls the entire desired damping term. -/
theorem recoil (H : Law γ₀ ν₀ σ k) (F : Band ν₀ R U j)
    (hR : 0 < R) (hM : 1 ≤ M) (hP : 0 < P) (hJ : 0 ≤ J)
    (hg : ∀ r, 0 < r → r ≤ 1 → bracket v^(j*3) * Morrey.mass v r f ≤ P*J*r^(2+ν₀))
    (he : M*(M^(-k)/(U*bracket v^j))^3 ≤
      64*R*Morrey.mass v (Morrey.span R*bracket v*(M^(-k)/(U*bracket v^j))) f) :
    M^(ν₀*k) ≤ fee R U P * J * M^(σ*k) := by
  have ha := H.angle
  have hm := zero_lt_one.trans_le hM
  have hx := bracket_pos v
  have hs := zero_lt_one.trans_le (Morrey.span_one hR)
  have hu := F.pos
  have ht := (F.geometry (bracket_ge_one v) hM H.exponent).2
  have hh := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hM (neg_nonpos.mpr H.exponent.le))
  have hw := (hg _ (by positivity) hh).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht
      (by positivity : 0 ≤ 2+ν₀)) (by positivity))
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_pow,← pow_mul] at he
  have hc : M^((ν₀-σ)*k) ≤ fee R U P * J := by
    rw [← mul_le_mul_iff_right₀ (show 0 < (M^(-k))^(2+ν₀) by positivity),
      ← H.lower_scale hm]
    refine he.trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hw
      (show 0 ≤ 64*R*U^3 by positivity)).trans_eq ?_)
    · ring
    · unfold fee
      ring
  have hz := mul_le_mul_of_nonneg_right hc (show 0 ≤ M^(σ*k) by positivity)
  rwa [← Real.rpow_add hm,show (ν₀-σ)*k+σ*k = ν₀*k by ring] at hz

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
