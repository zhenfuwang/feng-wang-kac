import FengWangKac.EntropyBalance

/-!
# The entropy estimate after smooth localization

The normalized bound is multiplied by the retained mass. This form
permits passage through the two spatial limits independently of the
choice of a score for the original particle law.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.SmoothParticle

variable {N : ℕ}

def mass (χ u : Configuration N → ℝ) := ∫ V, χ V * u V

def demand (f : Velocity → ℝ) (C c R : ℝ) (χ u : Configuration N → ℝ) :=
  let p := mass χ u
  let G := localizedDensity χ u p
  p * (-(∫ V, logTestDensity f G V) -
    C * R * (normalizedEntropy G (tensorDensity f) + 1 / N) - C * exp (-c * R ^ 2))

end FengWangKac.SmoothParticle
