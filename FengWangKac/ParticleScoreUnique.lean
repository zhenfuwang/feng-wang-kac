import FengWangKac.KacWeightedEntropy
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Uniqueness of the weak particle score

For each particle, smooth scalar tests multiplied by constant directions
identify the density times the score as a locally integrable vector field.
This determines the score wherever the density is nonzero. The entropy
production is independent of the representative even when the density
vanishes, including for energy-localized densities.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

namespace HasWeakScore

variable {F : Configuration N → ℝ} {A B : Configuration N → Configuration N}

private theorem scalar_test (ha : HasWeakScore F A) (i : Fin N)
    {g : Configuration N → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (p : Velocity) :
    ⟪p,∫ V, g V • (F V • A V i)⟫_ℝ =
      -(∫ V, particleDivergence (fun W => g W • p) i V * F V) := by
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
theorem weighted_ae_eq (ha : HasWeakScore F A) (hb : HasWeakScore F B) :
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

theorem ae_eq_on_support (ha : HasWeakScore F A) (hb : HasWeakScore F B) :
    ∀ᵐ V ∂volume, F V ≠ 0 → A V = B V := by
  filter_upwards [ha.weighted_ae_eq hb] with V hv hF
  exact smul_right_injective (Configuration N) hF hv

/-- For a positive density the two scores agree almost everywhere for
Lebesgue measure. -/
theorem ae_eq_of_pos (ha : HasWeakScore F A) (hb : HasWeakScore F B)
    (hp : ∀ᵐ V ∂volume, 0 < F V) : A =ᵐ[volume] B := by
  filter_upwards [ha.ae_eq_on_support hb,hp] with V hv hF
  exact hv hF.ne'

theorem dissipationDensity_ae_eq (ha : HasWeakScore F A) (hb : HasWeakScore F B) :
    dissipationDensity F A =ᵐ[volume] dissipationDensity F B := by
  filter_upwards [ha.ae_eq_on_support hb] with V hv
  by_cases hz : F V = 0
  · simp [dissipationDensity,hz]
  · rw [dissipationDensity,dissipationDensity,hv hz]

theorem integrable_dissipationDensity_iff (ha : HasWeakScore F A) (hb : HasWeakScore F B) :
    Integrable (dissipationDensity F A) ↔ Integrable (dissipationDensity F B) :=
  integrable_congr (ha.dissipationDensity_ae_eq hb)

theorem dissipation_eq (ha : HasWeakScore F A) (hb : HasWeakScore F B) :
    dissipation F A = dissipation F B :=
  integral_congr_ae (ha.dissipationDensity_ae_eq hb)

theorem weightedLoss_eq (ha : HasWeakScore F A) (hb : HasWeakScore F B) (ψ : ℝ → ℝ) :
    weightedLoss ψ F A = weightedLoss ψ F B := by
  apply integral_congr_ae
  filter_upwards [ha.dissipationDensity_ae_eq hb] with V hv
  rw [hv]

end HasWeakScore

/-- One may change the chosen score separately at almost every positive
time without changing the weighted entropy law. -/
theorem WeightedKacEntropyLaw.congr_score {F : ℝ → Configuration N → ℝ}
    {A B : ℝ → Configuration N → Configuration N} (h : WeightedKacEntropyLaw F A)
    (ha : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F s) (A s))
    (hb : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), HasWeakScore (F s) (B s)) :
    WeightedKacEntropyLaw F B := by
  refine ⟨h.finite,fun ψ hψ hrange r t hr ht => ?_⟩
  obtain ⟨hi,hle⟩ := h.production ψ hψ hrange r t hr ht
  have he : (fun s => weightedLoss ψ (F s) (A s)) =ᵐ[volume.restrict (uIoc r t)]
      (fun s => weightedLoss ψ (F s) (B s)) := by
    rw [uIoc_of_le ht]
    have hsub : Ioc r t ⊆ Ioi 0 := fun s hs => hr.trans_lt hs.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ha,
      ae_restrict_of_ae_restrict_of_subset hsub hb] with s hs hs'
    exact hs.weightedLoss_eq hs' ψ
  rw [intervalIntegral.integral_congr_ae_restrict he] at hle
  exact ⟨hi.congr_ae he,hle⟩

end FengWangKac
