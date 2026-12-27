import FengWangKac.BoltzmannJumpWeightedGain

/-! # An integrated one-step comparison for a reversible bounded jump -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Jump

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {J : Jump μ} {F P B G U E A : α → ℝ} {L K a b c r s t : ℝ}

def scoreFlux (J : Jump μ) (F P B : α → ℝ) (z : α × Direction) :=
  F z.1 * J.move (score F P B) z

variable [SFinite μ]

theorem Update.comparison (h : J.Update L P A)
    (hn : ∀ᵐ x ∂μ, 0 ≤ F x) (hs : ∀ᵐ z ∂J.law, 0 < F z.1 → 0 < F (J.target z))
    (hg : ∀ x, 0 < G x) (hm : ∀ x, 0 ≤ E x + log (G x))
    (he : ∀ z, B z.1 - B (J.target z) ≤ E z.1 + log (G (J.target z)))
    (hj : Integrable (J.scoreFlux F P B) J.law)
    (hi : Integrable (fun x => F x * G x) μ)
    (ha : Integrable (fun x => F x * G x * A x) μ)
    (hb : Integrable (fun x => F x * (E x - 1)) μ) :
    (∫ z, J.scoreFlux F P B z ∂J.law) ≤
      L * (∫ x, F x * (G x * A x) + F x * (E x - 1) ∂μ) := by
  let U := fun x => F x * G x
  let Y := fun x => F x * (E x - 1)
  have ht := J.balanced.integrable_comp_of_integrable (h.gainFlux_integrable (U := U) hi ha)
  simp only [Function.comp_def] at ht
  have hw := h.bounded.source hb
  have hk : J.scoreFlux F P B ≤ᵐ[J.law] fun z => J.gainFlux P U (J.flip z) + Y z.1 := by
    filter_upwards [J.ae_first hn,J.ae_target hn,hs] with z hx hy hz
    change F z.1 * (score F P B (J.target z) - score F P B z.1) ≤
      J.gainFlux P U (J.flip z) + Y z.1
    rw [gainFlux,target_flip]
    exact tangent hx hy hz h.pos (hg _) (he z)
  refine (integral_mono_ae hj (ht.add'' hw) hk).trans ?_
  rw [integral_add ht hw,h.gainFlux_integral hi ha,h.bounded.source_integral hb,
    ← integral_add (h.gain_integrable hi ha) (h.bounded.frequency_integrable hb),
    ← integral_const_mul]
  have hu : Integrable (fun x => F x * (G x * A x)) μ := by
    simp_rw [← mul_assoc]
    exact ha
  refine integral_mono_ae ((h.gain_integrable hi ha).add'' (h.bounded.frequency_integrable hb))
    ((hu.add'' hb).const_mul L) ?_
  filter_upwards [hn] with x hx
  exact h.collapse x hx (hg x) (hm x)

end Jump

end FengWangKac.Boltzmann
