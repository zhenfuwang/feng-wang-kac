import FengWangKac.BoltzmannSharpPeakMass

/-! # Exact scaling at strictly supercritical exponents -/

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

/-- No relation between the excess σ and the angular index ν is imposed. -/
structure Law (γ₀ ν σ k : ℝ) : Prop where
  soft : VerySoft γ₀
  sum : γ₀ + (2+ν) = -σ
  angle : 0 < ν
  positive : 0 < σ
  scale : (1-σ)*k = 1

namespace Law

theorem make (hγ₀ : VerySoft γ₀) (h : γ₀+ν₀ < -2) (hn : 0 < ν₀) :
    Law γ₀ ν₀ (-2-γ₀-ν₀) (1-(-2-γ₀-ν₀))⁻¹ :=
  ⟨hγ₀,by ring,hn,by linarith,mul_inv_cancel₀ (by linarith [hγ₀.1])⟩

variable (H : Law γ₀ ν₀ σ k)
include H

theorem small : ν₀ < 1 := by linarith [H.sum,H.positive,H.soft.1]

theorem exponent : 0 < k := by
  have hh : 0 < 1-σ := by linarith [H.angle,H.soft.1,H.sum]
  exact pos_of_mul_pos_right (by rw [H.scale]; norm_num) hh.le

theorem p_pos : 0 < σ*k := mul_pos H.positive H.exponent
theorem q_pos : 0 < ν₀*k := mul_pos H.angle H.exponent

theorem drift : 1-k*(γ₀+3) = ν₀*k := by
  linarith only [H.scale,congrArg (fun x => x*k) H.sum]

theorem lower_scale (hM : 0 < M) :
    M*(M^(-k))^3 = (M^(-k))^(2+ν₀) * M^((ν₀-σ)*k) := by
  rw [← Real.rpow_mul_natCast hM.le,← Real.rpow_mul hM.le,← Real.rpow_add hM]
  have hs : 1 + -k*((3:ℕ):ℝ) = -k*(2+ν₀) + (ν₀-σ)*k := by
    push_cast
    linarith only [H.scale]
  rw [← hs,Real.rpow_add hM,Real.rpow_one]

theorem frequency_bound (hγ : VerySoft γ) (he : γ₀ ≤ γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v)
    (hP : 0 < P) (hJ : 1 ≤ J)
    (hg : ∀ r, 0 < r → Morrey.mass v r f ≤ P*J*r^(2+ν₀)) :
    loss γ f v ≤ Morrey.price γ₀ * (f v)^(ν₀*k) +
      lossCost ν₀ σ P * J * (f v)^(σ*k) := by
  have hp := hf.pos v
  have hj := zero_lt_one.trans_le hJ
  have hh := frequency hγ H.soft he H.positive H.sum hf hc hm
    (show 0 < (f v)^(-k) by positivity) (by positivity : 0 ≤ P*J) hg
  rw [Balance.inner hp,H.drift,Balance.outer hp,show (2:ℝ)/2 = 1 by norm_num,Real.one_rpow] at hh
  have hz := one_le_mul_of_one_le_of_one_le hJ (Real.one_le_rpow hv H.p_pos.le)
  unfold lossCost
  linarith only [hh,hz]

end Law

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
