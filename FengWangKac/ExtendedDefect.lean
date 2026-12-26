import FengWangKac.ExtendedDissipation
import FengWangKac.LowEnergyDefect
import FengWangKac.LandauNondivergence

/-!
# Proposition 3.5 for arbitrary densities supported on the low-energy set

The left side and the dissipation use the extended domains specified
in ExtendedDissipation. When the right side is finite the defect is
absolutely integrable and the estimate is the ordinary real inequality.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

open RareEvent

theorem extended_defect_estimate (a : InitialBounds) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ u, InitialDensity a (u 0) →
      IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 < t → ∀ {N : ℕ}, 0 < N → ∀ F : Configuration N → ℝ,
      (∀ᵐ V ∂volume, 0 ≤ F V) → (∫ V, F V) = 1 →
      (∀ᵐ V ∂volume, F V ≠ 0 → V ∈ lowEnergy (energyThreshold a.L₀) N) →
      ∀ R : ℝ, 0 < R →
      extendedDefect (u t) F ≤ extendedDissipation F (u t) +
        ↑(C*R) * (perParticle N volume F (tensorDensity (u t)) + ↑(1/(N:ℝ))) +
        ↑(C * exp (-c * R ^ 2)) := by
  obtain ⟨C,hC,c,hc,h⟩ := defect_estimate_of_local_norms a
  refine ⟨C,hC,c,hc,?_⟩
  intro u hi hu hs hb t ht N hn F hp hm hk R hR
  by_cases he : FiniteEntropy volume F (tensorDensity (u t))
  · rw [perParticle_of_finite N he,← EReal.coe_add,← EReal.coe_mul]
    by_cases hd : FiniteRelativeDissipation F (u t)
    · obtain ⟨P,hP,hd⟩ := hd
      obtain ⟨σ,hσ⟩ := hu.exists_frame
      obtain ⟨hi',he'⟩ := h u σ hi hσ hs hb t ht hn F P hp hm hk he.integrable hP hd
      rw [extendedDefect_of_integrable hi',extendedDissipation_of_finite hP hd,
        ← EReal.coe_add,← EReal.coe_add]
      exact EReal.coe_le_coe (he' R hR)
    rw [extendedDissipation_of_not_finite hd,EReal.top_add_coe,EReal.top_add_coe]
    exact le_top
  rw [perParticle_of_not_finite hn he,EReal.top_add_coe,
    EReal.coe_mul_top_of_pos (mul_pos hC hR),EReal.add_top_of_ne_bot extendedDissipation_ne_bot,
    EReal.top_add_coe]
  exact le_top

end FengWangKac
