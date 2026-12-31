import FengWangKac.BoltzmannHSLnLate

/-! # A common L¹ relaxation time for all approximants -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem Scheme.uniform_l1 (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hε : 0 < ε) :
    ∃ T ≥ (0:ℝ), ∀ n, ∀ t ≥ T, velocityL1 (S.path n t) (equilibriumDensity f) ≤ ε := by
  obtain ⟨T,hT,h⟩ := S.relaxation hb (show 0 < ε^2/2 by positivity)
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary S.heat (bulk f)
  refine ⟨T,hT.le,?_⟩
  intro n t ht
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n (hT.le.trans ht)
  refine (LongTime.pinsker hf hg).trans ((Real.sqrt_le_iff).mpr ⟨hε.le,?_⟩)
  change 2 * velocityEntropy (S.path n t) (equilibriumDensity f) ≤ ε^2
  linarith only [h n t ht]

end Continuation.Viscosity
end FengWangKac.Boltzmann
