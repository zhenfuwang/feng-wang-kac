import FengWangKac.BoltzmannJumpComparison
import FengWangKac.SharpRosenthalTest

/-! # Separating the original entropy flux from a bounded correction -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Jump

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {J : Jump μ} {F P B G U E A : α → ℝ} {L K a b c r s t : ℝ}

open Sharp.Rosenthal

theorem score_eq (h : J.FiniteTerms F P) (hf : ∀ᵐ x ∂μ, 0 ≤ F x) (hp : ∀ x, 0 < P x)
    (B : α → ℝ) :
    J.scoreFlux F P B =ᵐ[J.law] fun z => J.logFlux F P z - F z.1 * J.move B z := by
  filter_upwards [J.ae_first hf,h.support] with z hz hs
  unfold scoreFlux logFlux move score likelihood
  rcases hz.eq_or_lt with h|h
  · rw [← h]
    ring
  rw [log_div (div_pos (hs h) (hp _)).ne' (div_pos h (hp _)).ne']
  ring

theorem Bounded.corrected_move (hb : J.Bounded L) (hi : Integrable F μ) (ht : Test B) :
    Integrable (fun z => F z.1 * J.move B z) J.law := by
  obtain ⟨C,hC⟩ := ht.bound
  simpa only [mul_comm] using hb.test_move hi ht.meas.aestronglyMeasurable
    (C := C) (fun x => (Real.norm_eq_abs _).trans_le (hC x))

theorem FiniteTerms.corrected (h : J.FiniteTerms F P) (hb : J.Bounded L)
    (hi : Integrable F μ) (hf : ∀ᵐ x ∂μ, 0 ≤ F x) (hp : ∀ x, 0 < P x) (ht : Test B) :
    Integrable (J.scoreFlux F P B) J.law :=
  (h.logarithm.sub (hb.corrected_move hi ht)).congr (score_eq h hf hp B).symm

theorem FiniteTerms.corrected_integral [SFinite μ] (h : J.FiniteTerms F P) (hb : J.Bounded L)
    (hi : Integrable F μ) (hf : ∀ᵐ x ∂μ, 0 ≤ F x) (hp : ∀ x, 0 < P x) (ht : Test B) :
    (∫ z, J.scoreFlux F P B z ∂J.law) =
      (∫ z, J.logFlux F P z ∂J.law) - ∫ x, F x * J.generator B x ∂μ := by
  rw [integral_congr_ae (score_eq h hf hp B),integral_sub h.logarithm (hb.corrected_move hi ht),
    test_generator (hb.corrected_move hi ht)]

end Jump

end FengWangKac.Boltzmann
