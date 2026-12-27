import FengWangKac.PreliminaryGaussian
import FengWangKac.LandauDerivativeAnisotropic

/-!
# Lemma 2.2 with constants chosen before both derivative bounds

The Gaussian upper bound suffices for all the coefficient estimates.
The lower bound on the coefficient comes from the common integrable
majorant and normalization. At the origin the radial estimate holds
for every unit direction. The projected cubic estimate with division
by the speed is stated only away from the origin.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

theorem anisotropic_estimates (H I : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ {a : InitialBounds}, a.H₀ = H → a.I₀ = I → a.L₀ = L →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → LandauAnisotropicBounds (u t) C c := by
  obtain ⟨A,hA,α,hα,hu⟩ := LocalLandauInputs.uniform_gaussian_upper_basic H I hL
  obtain ⟨C,hC,c,hc,ha⟩ := landau_anisotropic_of_gaussian hA hα
  refine ⟨C,hC,c,hc,?_⟩
  intro a hH hI h₀ u σ hi h hs hb t ht
  have hf := (h.upper_trace hi hs hb).local_inputs
  exact ha _ (h.nonneg t ht) (hf.mass t ht) (ae_of_all _ (hu hH.le hI.le h₀ u hf t ht))

/-- The two radial estimates and the projected cubic inequality with
a single common constant, as written in Lemma 2.2. -/
theorem radial_and_cubic_estimates (H I : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ B > (0 : ℝ), ∀ {a : InitialBounds}, a.H₀ = H → a.I₀ = I → a.L₀ = L →
      ∀ u σ, InitialDensity a (u 0) → IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ t, 0 ≤ t → ∀ v p,
        (∀ e, ‖e‖ = 1 → cross v e = 0 →
          B⁻¹ / bracket v ^ 3 ≤ landauQuadratic (u t) v e ∧
          landauQuadratic (u t) v e ≤ B / bracket v ^ 3 ∧
          |fderiv ℝ (fun x => landauQuadratic (u t) x e) v p| ≤ B / bracket v ^ 3 * ‖p‖) ∧
        (v ≠ 0 → |fderiv ℝ (fun x => landauQuadratic (u t) x p) v p| ≤ B * ‖p‖ / ‖v‖ *
          (‖transverseProjection v p‖ ^ 2 / bracket v + ‖radialProjection v p‖ ^ 2 / bracket v ^ 3)) := by
  obtain ⟨C,hC,c,hc,ha⟩ := anisotropic_estimates H I hL
  let B := max C c⁻¹
  have hCB : C ≤ B := le_max_left _ _
  have hB := hC.trans_le hCB
  have hcB : B⁻¹ ≤ c := (inv_le_comm₀ hB hc).mpr (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro a hH hI h₀ u σ hi h hs hb t ht v p
  have hf := ha hH hI h₀ u σ hi h hs hb t ht
  have hv := bracket_pos v
  constructor
  · intro e he hve
    obtain ⟨hl,hu⟩ := hf.radial v e he hve
    have hu' := div_le_div_of_nonneg_right hCB (by positivity : 0 ≤ bracket v ^ 3)
    exact ⟨(div_le_div_of_nonneg_right hcB (by positivity)).trans hl, hu.trans hu',
      (hf.radial_derivative v e p he hve).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))⟩
  · intro hn
    exact (hf.cubic_projected v p hn).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (norm_nonneg _))
        (norm_nonneg _)) (by positivity))

end FengWangKac
