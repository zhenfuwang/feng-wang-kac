import FengWangKac.BoltzmannExtendedCost
import FengWangKac.BoltzmannJumpDuality

/-! # Finiteness of the jump terms for a bounded likelihood -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {F G : α → ℝ} {J : Jump μ} {C L : ℝ}

namespace Jump

theorem logFlux_eq (hf : ∀ᵐ a ∂μ, 0 ≤ F a) (hg : ∀ a, 0 < G a)
    (hs : ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z)) :
    J.logFlux F G =ᵐ[J.law] fun z => F z.1 * J.move (fun w => log (likelihood F G w)) z := by
  filter_upwards [hs,J.ae_first hf] with z hz ha
  rcases ha.eq_or_lt with h|h
  · simp [logFlux,← h]
  have hu : 0 < likelihood F G (J.target z) := div_pos (hz h) (hg _)
  have hv : 0 < likelihood F G z.1 := div_pos h (hg _)
  rw [logFlux,log_div hu.ne' hv.ne']
  rfl

theorem Bounded.move_product (hw : J.Bounded L) (hi : MemLp F 2 μ) (hl : MemLp G 2 μ) :
    Integrable (fun z => F z.1 * J.move G z) J.law :=
  (hw.source_L2 hi).integrable_mul ((hw.target_L2 hl).sub (hw.source_L2 hl))

theorem Bounded.log_integral [SFinite μ] (hw : J.Bounded L) (hi : MemLp F 2 μ)
    (hl : MemLp (fun a => log (likelihood F G a)) 2 μ)
    (hf : ∀ᵐ a ∂μ, 0 ≤ F a) (hg : ∀ a, 0 < G a)
    (hs : ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z)) :
    (∫ z, J.logFlux F G z ∂J.law) =
      ∫ a, F a * J.generator (fun w => log (likelihood F G w)) a ∂μ :=
  (integral_congr_ae (logFlux_eq hf hg hs)).trans
    (test_generator (hw.move_product hi hl)).symm

theorem Bounded.finite_terms (hw : J.Bounded L) (hi : MemLp F 2 μ)
    (hl : MemLp (fun a => log (likelihood F G a)) 2 μ)
    (hf : ∀ᵐ a ∂μ, 0 ≤ F a) (hg : ∀ a, 0 < G a) (hm : Integrable G μ)
    (hs : ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z))
    (hb : ∀ᵐ a ∂μ, ‖likelihood F G a‖ ≤ C) : J.FiniteTerms F G := by
  have hp : AEStronglyMeasurable (likelihood F G) μ :=
    (hi.1.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
  have hlog := (hw.move_product hi hl).congr (logFlux_eq hf hg hs).symm
  have he : Integrable (J.excessFlux F G) J.law := by
    apply ((hw.move hm).bdd_mul' (J.source_meas hp)
      (J.ae_first (p := fun a => ‖likelihood F G a‖ ≤ C) hb)).congr
    filter_upwards with z
    unfold excessFlux Jump.move likelihood
    field_simp [(hg z.1).ne']
  have ha := (hw.source hm).bdd_mul' (J.target_meas hp)
    (J.ae_target (p := fun a => ‖likelihood F G a‖ ≤ C) hb)
  have hd := (hw.target hm).bdd_mul' (J.source_meas hp)
    (J.ae_first (p := fun a => ‖likelihood F G a‖ ≤ C) hb)
  refine ⟨hs,hlog,?_,he⟩
  apply (((ha.sub' hd).add'' he).sub' hlog).congr
  filter_upwards with z
  linarith only [J.entropy_algebra F hg z]

end Jump
end FengWangKac.Boltzmann
