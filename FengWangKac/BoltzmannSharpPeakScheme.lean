import FengWangKac.BoltzmannSharpPeakDrift

/-! # Uniform endpoint peak inequality along the viscosity scheme -/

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

/-- The coefficient is integrable uniformly on every translated unit
interval. Both exponents are exact even for very fast maxima. -/
theorem scheme (H : Law γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ n, ∀ t ≥ 0,
      ∀ v, (∀ w, S.path n t w ≤ S.path n t v) → 1 ≤ S.path n t v →
      softQ (S.law n) (exponent γ n) (S.path n t) v ≤
        G*(1+PolynomialLimit.dissipation i S n t)*(S.path n t v)^(1+σ*k) -
        (S.path n t v)^(1+ν₀*k) := by
  obtain ⟨K,hK,hk⟩ := S.moments 2
  obtain ⟨i,hi⟩ := drift H hb (add_pos b.second_pos S.extra.second_pos) K (Fisher.cubicCap f)
  obtain ⟨R,hR,hr⟩ := UniformScore.global_scheme i S hb H.small
  obtain ⟨G,hG,hg⟩ := hi R hR
  refine ⟨i+21,G,hG,fun n t ht v hm hv => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) K :=
    ⟨Relaxation.weight_int hs (by decide),hk n t ht⟩
  exact hg (Dominates.of_scheme S n) (S.kinetic n) (exponent_range S.below n).1.le
    hs h₂ (S.cubic n ht)
    (le_add_of_nonneg_right (PolynomialLimit.dissipation_nonneg _ S n ht))
    v hm hv (hr n t ht v).2

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
