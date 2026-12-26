import FengWangKac.LowEnergyEntropyEvolution
import FengWangKac.KacWeakUniqueness

/-!
# Time evolution of relative entropy in the full weak solution class

Uniqueness follows from the prescribed product datum. Every weak solution
starting from that datum has the low-energy relative entropy inequality.
The corresponding weak scores and their Fisher estimate are consequences.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac.IsWeakKacSolution

variable {N : ℕ} {a : InitialBounds} {f : ℝ → Velocity → ℝ}
  {σ : ℝ → Velocity → DiffusionFrame} {F : ℝ → Configuration N → ℝ}

theorem low_energy_entropy_evolution (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a (f 0))
    (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f)
    (h₀ : F 0 = tensorDensity (f 0)) :
    ∃ A, LowEnergyEntropyEvolution a f F A :=
  FengWangKac.low_energy_entropy_evolution hn hi h hs hb hF h₀
    (hF.unique_product hn hi (Filter.EventuallyEq.of_eq h₀))

/-- Lemma 3.4 in integrated form, with the normalized low-energy density
as in Definition 3.1. Both D and the integrated defect are integrable
in time. The weak relative score exists at every nonnegative time. -/
theorem low_energy_relative_entropy (hF : IsWeakKacSolution F) (hn : 0 < N)
    (hi : InitialDensity a (f 0))
    (h : IsClassicalLandauSolution f σ)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hb : LocallyBoundedLandau f)
    (h₀ : F 0 = tensorDensity (f 0)) :
    ∃ P : ℝ → Configuration N → Configuration N, ∀ t : ℝ, 0 ≤ t →
      HasWeakRelativeScore (lowEnergyLaw a.L₀ F t) (f t) (P t) ∧
      0 ≤ dissipation (lowEnergyLaw a.L₀ F t) (P t) ∧
      IntervalIntegrable (fun s => dissipation (lowEnergyLaw a.L₀ F s) (P s)) volume 0 t ∧
      IntervalIntegrable (fun s => integratedDefect (f s) (lowEnergyLaw a.L₀ F s)) volume 0 t ∧
      normalizedEntropy (lowEnergyLaw a.L₀ F t) (tensorDensity (f t)) ≤
        normalizedEntropy (lowEnergyLaw a.L₀ F 0) (tensorDensity (f 0)) +
          ∫ s in (0:ℝ)..t, -dissipation (lowEnergyLaw a.L₀ F s) (P s) +
            integratedDefect (f s) (lowEnergyLaw a.L₀ F s) :=
  FengWangKac.low_energy_relative_entropy hn hi h hs hb hF h₀
    (hF.unique_product hn hi (Filter.EventuallyEq.of_eq h₀))

end FengWangKac.IsWeakKacSolution
