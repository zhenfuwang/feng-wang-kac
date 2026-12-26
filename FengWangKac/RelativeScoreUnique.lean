import FengWangKac.DefectRelative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the weak relative score up to the density weight

The reference logarithmic gradient cancels when subtracting the two
distributional identities. The reference density needs no regularity
assumption for the uniqueness statement.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.HasWeakRelativeScore

variable {N : ℕ} {F : Configuration N → ℝ} {f : Velocity → ℝ}
  {A B : Configuration N → Configuration N}

private theorem scalar_test (ha : HasWeakRelativeScore F f A) (i : Fin N)
    {g : Configuration N → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (p : Velocity) :
    ⟪p,∫ V, g V • (F V • A V i)⟫_ℝ =
      -(∫ V, (particleDivergence (fun W => g W • p) i V +
          ⟪g V • p, logGradient f (V i)⟫_ℝ) * F V) := by
  have hi := (ha.integrable i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    hg.continuous hk
  have he : ⟪p,∫ V, g V • (F V • A V i)⟫_ℝ =
      ∫ V, ⟪p,g V • (F V • A V i)⟫_ℝ :=
    ((innerSL ℝ p).integral_comp_comm hi).symm
  have hc : HasCompactSupport (fun W => g W • p) :=
    hk.comp_left (g := fun r => r • p) (zero_smul _ _)
  rw [he,ha.weak i _ ((hg.of_le (by simp)).smul contDiff_const) hc,neg_neg]
  apply integral_congr_ae
  filter_upwards with V
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm p]
  ring

/-- Equality of the weighted scores holds without any sign or support
hypothesis on F. -/
theorem weighted_ae_eq (ha : HasWeakRelativeScore F f A) (hb : HasWeakRelativeScore F f B) :
    (fun V => F V • A V) =ᵐ[volume] (fun V => F V • B V) := by
  have he (i : Fin N) : ∀ᵐ V ∂volume, F V • A V i = F V • B V i := by
    apply ae_eq_of_integral_contDiff_smul_eq (ha.integrable i).locallyIntegrable
      (hb.integrable i).locallyIntegrable
    intro g hg hk
    apply ext_inner_left ℝ
    intro p
    exact (ha.scalar_test i hg hk p).trans (hb.scalar_test i hg hk p).symm
  filter_upwards [ae_all_iff.mpr he] with V hv
  exact funext hv

theorem ae_eq_on_support (ha : HasWeakRelativeScore F f A) (hb : HasWeakRelativeScore F f B) :
    ∀ᵐ V ∂volume, F V ≠ 0 → A V = B V := by
  filter_upwards [ha.weighted_ae_eq hb] with V hv hF
  exact smul_right_injective (Configuration N) hF hv

theorem dissipationDensity_ae_eq (ha : HasWeakRelativeScore F f A) (hb : HasWeakRelativeScore F f B) :
    dissipationDensity F A =ᵐ[volume] dissipationDensity F B := by
  filter_upwards [ha.ae_eq_on_support hb] with V hv
  by_cases hz : F V = 0
  · simp [dissipationDensity,hz]
  · rw [dissipationDensity,dissipationDensity,hv hz]

theorem dissipation_congr (ha : HasWeakRelativeScore F f A) (hb : HasWeakRelativeScore F f B) :
    dissipation F A = dissipation F B :=
  integral_congr_ae (ha.dissipationDensity_ae_eq hb)

end FengWangKac.HasWeakRelativeScore
