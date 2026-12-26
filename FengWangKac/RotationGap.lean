import FengWangKac.RotationDecomposition
import FengWangKac.RotationCoercivity

/-!
# Angular coercivity for the Coulomb Fisher estimate

The even spectral gap and the comparison for the logarithmic Hessian
give the constant 12/5. It exceeds the loss 9/4 in the radial square.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac.Rotation

variable {ρ F g : Velocity → ℝ}

theorem Weight.even_gap (h : Weight ρ) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, g (-x) = g x) (j : Fin 3) :
    6 * avg ρ (fun x => (X j g x)^2) ≤ ∑ i, avg ρ (fun x => (X i (X j g) x)^2) :=
  h.even_gap_of_expansion (fun _ hp => even_expansion hp) hg he j

theorem Weight.log_coercivity (h : Weight ρ)
    (hF : ContDiff ℝ ∞ F) (hpos : ∀ x, 0 < F x) (he : ∀ x, F (-x) = F x) :
    12 / 5 * (∑ j, avg ρ (fun x => F x * (X j (fun z => log (F z)) x) ^ 2)) ≤
      ∑ i, ∑ j, avg ρ (fun x =>
        F x * (X i (X j (fun z => log (F z))) x) ^ 2) :=
  h.log_coercivity_of_expansion (fun _ hp => even_expansion hp) hF hpos he

end FengWangKac.Rotation
