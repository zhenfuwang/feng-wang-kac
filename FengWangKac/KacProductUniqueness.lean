import FengWangKac.KacReciprocalUniqueness
import FengWangKac.KacProductExistence

/-!
# Weak uniqueness at product initial data

The constructed solution has a Gaussian envelope. Comparing each of
two arbitrary weak solutions with it identifies the original solutions
at every nonnegative time. Neither of them needs a density bound.

The conclusions spell out `UniqueWeakKacFrom` to keep this module
independent of the rate reduction and the Fisher information estimates.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}
  {F : ℝ → Configuration N → ℝ}

/-- At product data specified almost everywhere, contraction for the
particle count in question suffices for uniqueness. -/
theorem product_uniqueness_of_reciprocal_ae
    (hcontr : ∀ U : ℝ → Configuration N → ℝ, IsWeakKacSolution U → ReciprocalContraction U)
    (hf : InitialDensity a f) (hF : IsWeakKacSolution F)
    (hi : F 0 =ᵐ[volume] tensorDensity f) :
    ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
      F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t := by
  obtain ⟨H,hH,h₀,hb⟩ := hf.exists_bounded_kac N
  have he : KacEnvelope H := hb
  have hFH : F 0 =ᵐ[volume] H 0 := hi.trans (Filter.EventuallyEq.of_eq h₀.symm)
  intro G hG hFG t ht
  have h₁ := unique_of_reciprocal_contraction hcontr hF hH he.energy_bounded hFH t ht
  have h₂ := unique_of_reciprocal_contraction hcontr hG hH he.energy_bounded
    (hFG.symm.trans hFH) t ht
  exact h₁.trans h₂.symm

/-- The pointwise product initial condition gives the same uniqueness statement. -/
theorem product_uniqueness_of_reciprocal
    (hcontr : ∀ U : ℝ → Configuration N → ℝ, IsWeakKacSolution U → ReciprocalContraction U)
    (hf : InitialDensity a f) (hF : IsWeakKacSolution F)
    (hi : F 0 = tensorDensity f) :
    ∀ {G : ℝ → Configuration N → ℝ}, IsWeakKacSolution G →
      F 0 =ᵐ[volume] G 0 → ∀ t, 0 ≤ t → F t =ᵐ[volume] G t :=
  product_uniqueness_of_reciprocal_ae hcontr hf hF (Filter.EventuallyEq.of_eq hi)

end FengWangKac
