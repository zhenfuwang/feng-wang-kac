import FengWangKac.BoltzmannHSEwDefs
import FengWangKac.BoltzmannContinuationMoments

/-! # Form of the limiting weighted Fisher production estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

def charge (K : ℝ) (m : ℕ) (f : Velocity → ℝ) :=
  K * (1 + information f)^m * (1 + Relaxation.moment 4 f)^m * (1 + info f)

/-- An eventual upper bound along the cutoff sequence. The sphere
inequality for the limiting kernel suffices if one can establish this
bound by passage to the limit in the collision integrals. -/
def WorkBound (b : Angular) (γ ν₀ K : ℝ) (m : ℕ) : Prop :=
  ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
    ∀ (hν : 0 < ν₀), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (∫ x, weight (before x).1 * variation γ f x
        ∂(full (tilted b (π/2) hν (stepSize_range zero_lt_one n).1) γ).law) ≤
          charge K m f + ε

end FengWangKac.Boltzmann.Fisher.Weighted
