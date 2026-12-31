import FengWangKac.BoltzmannCriticalExtension
import FengWangKac.BoltzmannHSUzFisher

/-! # Global propagation of chaos through the critical line -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

/-- Global quantitative propagation of chaos on the critical line.
Only the initial datum and collision law enter the hypotheses. -/
theorem critical (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ = -2) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) :=
  Critical.of_local_fisher hf hb hγ hg hd hc (Fisher.LocalCap.local_fisher hγ hb)

/-- The critical and subcritical regimes share the same solution class,
particle family, uniqueness criterion and long-time conclusions. -/
theorem through_critical (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : -2 ≤ γ + ν₀) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  rcases hc.eq_or_lt with h|h
  · exact critical hf hb hγ hg hd h.symm
  exact subcritical hf hb hγ hg hd h

end Continuation
end FengWangKac.Boltzmann
