import FengWangKac.WeakLocalizationGenerator
import FengWangKac.Cutoff

/-!
# Localization of weak solutions of the Kac master equation

Section 3.1 of Feng and Wang, arXiv:2612.05077v1. We test the original
weak equation against a product of an energy multiplier and a compactly
supported test function. Commutation of the generator with that multiplier
transfers the weak equation, including both integrability conditions.
-/

noncomputable section

open MeasureTheory Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {L : ℝ}

/-- The high-energy branch vanishes below the transition region of the
smooth cutoff. The supports of the branches can overlap in that region. -/
theorem complementaryCutoff_support (hN : 0 < N) (G : Configuration N → ℝ) (q : ℝ) :
    Function.support (localizedDensity (1 - energyCutoff (smoothCutoff L)) G q) ⊆
      energyTail (energyThreshold L) N := by
  intro V hV
  by_contra hv
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : energy V ≤ (energyThreshold L - 1) * N := le_of_not_gt hv
  have hone : energyCutoff (smoothCutoff L) V = 1 := smoothCutoff_one L _
    (div_nonneg (hn.le.trans (energy_ge_count V)) hn.le) ((div_le_iff₀ hn).mpr hle)
  apply hV
  simp [localizedDensity, hone]

namespace IsWeakKacSolution

/-- Localization by a smooth nonnegative function of energy with finite
positive initial mass. Bounded cutoffs are included. An unbounded weight is
also allowed if its initial integral is finite and nonzero. -/
theorem localized_radial (h : IsWeakKacSolution F) {ψ : ℝ → ℝ} {p : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ₀ : ∀ r, 0 ≤ r → 0 ≤ ψ r) (hp : 0 < p)
    (hm : (∫ V, ψ (energy V) * F 0 V) = p) :
    IsWeakKacSolution (fun t => localizedDensity (ψ ∘ energy) (F t) p) := by
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne hp.ne')
  constructor
  · intro t ht
    filter_upwards [h.nonneg t ht] with V hv
    have hE := (Nat.cast_nonneg N).trans (energy_ge_count V)
    exact div_nonneg (mul_nonneg (hψ₀ _ hE) hv) hp.le
  · intro t ht
    have he := (h.preservesEnergyLaw ht ψ hψ.continuous.measurable hi).2
    exact integral_localizedDensity hp (he.trans hm)
  · intro φ hφ hc t ht
    let χ : Configuration N → ℝ := ψ ∘ energy
    have hu : ContDiff ℝ ∞ (χ * φ) :=
      (hψ.comp contDiff_energy).mul hφ
    obtain ⟨hs, htint, heq⟩ := h.weak (χ * φ) hu hc.mul_left t ht
    have hgen (s : ℝ) :
        (fun V => kacGenerator φ V * localizedDensity χ (F s) p V) =ᵐ[volume]
          (fun V => (kacGenerator (χ * φ) V * F s V) / p) := by
      filter_upwards [kacGenerator_mul_energy_ae (hψ.differentiable (by simp)) hφ] with V hv
      simp only [χ, localizedDensity, Function.comp_apply, hv]
      ring
    have hgenint (s : ℝ) :
        (∫ V, kacGenerator φ V * localizedDensity χ (F s) p V) =
          (∫ V, kacGenerator (χ * φ) V * F s V) / p := by
      rw [integral_congr_ae (hgen s), integral_div]
    have htest (s : ℝ) :
        (∫ V, φ V * localizedDensity χ (F s) p V) = (∫ V, (χ * φ) V * F s V) / p := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with V
      simp only [localizedDensity, Pi.mul_apply]
      ring
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [hs] with s hsi
      exact (hsi.div_const p).congr (hgen s).symm
    · change IntervalIntegrable
        (fun s => ∫ V, kacGenerator φ V * localizedDensity χ (F s) p V) volume 0 t
      simp_rw [hgenint]
      exact htint.div_const p
    · change (∫ V, φ V * localizedDensity χ (F t) p V) =
        (∫ V, φ V * localizedDensity χ (F 0) p V) +
        ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * localizedDensity χ (F s) p V
      simp_rw [htest, hgenint, intervalIntegral.integral_div, heq, add_div]

/-- Definition 3.1 with the multiplier evaluated at energy per particle. -/
theorem localized (h : IsWeakKacSolution F) {ξ : ℝ → ℝ} {p : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ∀ r, 0 ≤ r → 0 ≤ ξ r) (hp : 0 < p)
    (hm : cutoffMass ξ (F 0) = p) :
    IsWeakKacSolution (fun t => localizedDensity (energyCutoff ξ) (F t) p) := by
  exact h.localized_radial (ψ := fun s => ξ (s / N))
    (hξ.comp (contDiff_id.div_const _))
    (fun _ hs => hξ₀ _ (div_nonneg hs (Nat.cast_nonneg _))) hp hm

/-- Both branches from Definition 3.1 solve the original master equation
with the indicated supports. The assumptions on the initial density
ensure the two normalizing constants are positive. -/
theorem smooth_branches (h : IsWeakKacSolution F) (hN : 0 < N) (hL : 0 < L)
    {f : Velocity → ℝ} (hinit : F 0 = tensorDensity f)
    (hf : ∀ v, 0 < f v) (hm : (∫ v, f v) = 1)
    (hg : ∀ᵐ v ∂volume, f v ≤ L * exp (-‖v‖ ^ 2 / L)) :
    let p := cutoffMass (N := N) (smoothCutoff L) (tensorDensity f)
    let low := fun t => localizedDensity (energyCutoff (smoothCutoff L)) (F t) p
    let high := fun t => localizedDensity (1 - energyCutoff (smoothCutoff L)) (F t) (1 - p)
    IsWeakKacSolution low ∧ IsWeakKacSolution high ∧
      (∀ t, Function.support (low t) ⊆ lowEnergy (energyThreshold L) N) ∧
      (∀ t, Function.support (high t) ⊆ energyTail (energyThreshold L) N) := by
  have hp := cutoffMass_pos_of_gaussian hN hL (fun v => (hf v).le) hm hg
  have hq := discardedMass_pos hN (tensorDensity_pos hf) (tensorDensity_mass_one hm) L
  refine ⟨?_, ?_, fun t => smoothCutoff_support hN (F t) _,
    fun t => complementaryCutoff_support hN (F t) _⟩
  · exact h.localized (smoothCutoff_smooth L) (fun r hr => (smoothCutoff_range L r hr).1)
      hp (by rw [hinit])
  · refine h.localized (ξ := fun s => 1 - smoothCutoff L s)
      (contDiff_const.sub (smoothCutoff_smooth L))
      (fun r hr => sub_nonneg.mpr (smoothCutoff_range L r hr).2) hq ?_
    rw [hinit]
    exact (energyCutoff_mass hN
      (ae_of_all _ (tensorDensity_nonneg (fun v => (hf v).le)))
      (tensorDensity_integrable (Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)))
      (tensorDensity_mass_one hm) (smoothCutoff_measurable L)
      (smoothCutoff_range L) (smoothCutoff_one L)).1

end IsWeakKacSolution

end FengWangKac
