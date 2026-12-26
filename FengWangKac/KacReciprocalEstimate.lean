import FengWangKac.KacReciprocal
import FengWangKac.SmoothParticleCutoff
import FengWangKac.KacEntropyYoungWeight

/-!
# Spatial comparison for the reciprocal entropy

The commutator error is eventually bounded uniformly over all probability
densities. At each fixed density it vanishes in the mollification limit.
No measurability of the error as a function of the density is required.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace FengWangKac

open SmoothParticle

def ReciprocalEstimate (N : ℕ) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∀ x, 0 ≤ x → ψ x ∈ Icc 0 1) → ∀ m : ℕ,
    ∃ B > (0 : ℝ), ∃ E : ℕ → (Configuration N → ℝ) → ℝ,
      (∀ᶠ n : ℕ in atTop, ∀ F : Configuration N → ℝ, Integrable F →
        (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
        E n F ∈ Icc 0 B ∧
        0 ≤ roundReciprocalRate (localEntropyWeight ψ m) n F +
          (∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff m) V) + E n F) ∧
      ∀ F : Configuration N → ℝ, Integrable F → (∀ᵐ V ∂volume, 0 ≤ F V) →
        (∫ V, F V) = 1 → Tendsto (fun n => E n F) atTop (𝓝 0)

end FengWangKac
