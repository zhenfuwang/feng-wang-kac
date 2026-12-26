import FengWangKac.GeneratorIntegral
import FengWangKac.MaxwellianStationary
import FengWangKac.MarkovWeak

/-!
# A stationary tensor Maxwellian for the singular weak master equation

The generator identity used below includes integrability across all
collision diagonals. The contraction theorem additionally uses existence
and uniqueness of the weak evolution on probability densities.
-/

noncomputable section
namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ}

theorem maxwellian_stationary :
    IsWeakKacSolution (fun _ => tensorDensity (N := N) maxwellian) :=
  maxwellian_stationary_of_generator kacGenerator_integral

theorem IsWeakKacSolution.contracts (h : IsWeakKacSolution F) (hw : WeakKacWellPosed N)
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) : MaxwellianEntropyContraction (F r) (F t) :=
  h.maxwellian_contraction hw maxwellian_stationary r t hr hrt

end FengWangKac
