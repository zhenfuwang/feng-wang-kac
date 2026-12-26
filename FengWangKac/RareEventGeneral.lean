import FengWangKac.RareEvent
import Mathlib.Data.EReal.Operations

/-!
# Proposition 5.5 with arbitrary probability densities

The underlying measure space is arbitrary. The relative entropy is infinite if
the first density charges a zero set of the second or if the integrand fails
to be integrable. In the absolutely continuous case the negative part is
integrable by the pointwise lower bound F - G. This convention thus includes
both disjoint supports and divergence of the positive part.

The finite inequalities use ordinary real integrals. Their extended versions
also apply when the reference vanishes on a set of positive measure.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac.RareEvent

variable {α : Type*} [MeasurableSpace α]

/-- Two probability densities with respect to a common measure. -/
structure Laws (μ : Measure α) (F G : α → ℝ) : Prop where
  nonneg : ∀ᵐ x ∂μ, 0 ≤ F x
  reference_nonneg : ∀ᵐ x ∂μ, 0 ≤ G x
  mass : ∫ x, F x ∂μ = 1
  reference_mass : ∫ x, G x ∂μ = 1

/-- The finite domain of the real entropy integral. -/
structure FiniteEntropy (μ : Measure α) (F G : α → ℝ) : Prop where
  ac : ∀ᵐ x ∂μ, G x = 0 → F x = 0
  integrable : Integrable (fun x => F x * log (F x / G x)) μ

/-- Total relative entropy with values in the extended reals. -/
def entropy (μ : Measure α) (F G : α → ℝ) : EReal := by
  classical
  exact if FiniteEntropy μ F G then ↑(∫ x, F x * log (F x / G x) ∂μ) else ⊤

variable {μ : Measure α} {F G : α → ℝ} {B : Set α} {p q : ℝ}

theorem entropy_of_finite (h : FiniteEntropy μ F G) :
    entropy μ F G = ↑(∫ x, F x * log (F x / G x) ∂μ) := by
  simp [entropy, h]

theorem entropy_of_not_finite (h : ¬FiniteEntropy μ F G) : entropy μ F G = ⊤ := by
  simp [entropy, h]

private theorem supporting_line {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hac : y = 0 → x = 0) (hr : 0 < r) :
    x * log r + x - r * y ≤ x * log (x / y) := by
  rcases hy.eq_or_lt with he|hy
  · simp [hac he.symm, ← he]
  rcases hx.eq_or_lt with rfl|hx
  · simpa using (mul_pos hr hy).le
  have h := mul_le_mul_of_nonneg_right
    (log_le_sub_one_of_pos (div_pos (mul_pos hr hy) hx)) hx.le
  rw [log_div (mul_pos hr hy).ne' hx.ne', log_mul hr.ne' hy.ne', sub_mul (r * y / x),
    div_mul_cancel₀ _ hx.ne'] at h
  rw [log_div hx.ne' hy.ne']
  linarith

namespace Laws

theorem integrable_left (h : Laws μ F G) : Integrable F μ :=
  Integrable.of_integral_ne_zero (h.mass.trans_ne one_ne_zero)

theorem integrable_right (h : Laws μ F G) : Integrable G μ :=
  Integrable.of_integral_ne_zero (h.reference_mass.trans_ne one_ne_zero)

/-- The negative part cannot cause divergence for absolutely continuous laws. -/
theorem integrable_negative (h : Laws μ F G)
    (hac : ∀ᵐ x ∂μ, G x = 0 → F x = 0) :
    Integrable (fun x => max 0 (-(F x * log (F x / G x)))) μ := by
  have hf := h.integrable_left.aemeasurable
  have hg := h.integrable_right.aemeasurable
  refine h.integrable_right.mono'
    (aemeasurable_const.max (hf.mul (hf.div hg).log).neg).aestronglyMeasurable ?_
  filter_upwards [h.nonneg, h.reference_nonneg, hac] with x hx hy ha
  have he := supporting_line hx hy ha zero_lt_one
  simp only [log_one, mul_zero, zero_add, one_mul] at he
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le hy (by linarith)

theorem reference_event_pos (h : Laws μ F G) (he : FiniteEntropy μ F G)
    (hq : 0 < ∫ x in B, F x ∂μ) : 0 < ∫ x in B, G x ∂μ := by
  refine (setIntegral_nonneg_of_ae h.reference_nonneg).lt_of_ne ?_
  intro hp
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h.reference_nonneg)
    h.integrable_right.integrableOn).mp hp.symm
  have hf : F =ᵐ[μ.restrict B] 0 := by
    filter_upwards [ae_restrict_of_ae he.ac, hz] with x ha hx
    exact ha hx
  exact hq.ne' (by simpa using integral_congr_ae hf)

/-- The contribution of one cell, valid also when its first mass is zero. -/
theorem cell (h : Laws μ F G) (he : FiniteEntropy μ F G)
    (hq : ∫ x in B, F x ∂μ = q) (hp : ∫ x in B, G x ∂μ = p) :
    q * log (q / p) ≤ ∫ x in B, F x * log (F x / G x) ∂μ := by
  have hq₀ : 0 ≤ q := (setIntegral_nonneg_of_ae h.nonneg).trans_eq hq
  rcases hq₀.eq_or_lt with hz|hq₀
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae h.nonneg)
      h.integrable_left.integrableOn).mp (hq.trans hz.symm)
    have heq : (fun x => F x * log (F x / G x)) =ᵐ[μ.restrict B] 0 := by
      filter_upwards [hzero] with x hx
      simp [hx]
    rw [← hz, integral_congr_ae heq]
    simp
  have hp₀ : 0 < p := (h.reference_event_pos he (hq.symm ▸ hq₀)).trans_eq hp
  let r := q / p
  have hr : 0 < r := div_pos hq₀ hp₀
  have hline : (fun x => F x * log r + F x - r * G x) ≤ᵐ[μ.restrict B]
      (fun x => F x * log (F x / G x)) := by
    filter_upwards [ae_restrict_of_ae h.nonneg, ae_restrict_of_ae h.reference_nonneg,
      ae_restrict_of_ae he.ac] with x hx hy ha
    exact supporting_line hx hy ha hr
  have iF : Integrable F (μ.restrict B) := h.integrable_left.integrableOn
  have iG : Integrable G (μ.restrict B) := h.integrable_right.integrableOn
  have hi := integral_mono_ae (((iF.mul_const (log r)).add iF).sub (iG.const_mul r))
    he.integrable.integrableOn hline
  rw [integral_sub' ((iF.mul_const (log r)).add iF) (iG.const_mul r),
    integral_add' (iF.mul_const (log r)) iF, integral_mul_const, integral_const_mul, hq, hp] at hi
  unfold r at hi
  rwa [div_mul_cancel₀ _ hp₀.ne', add_sub_cancel_right] at hi

theorem nonneg_entropy (h : Laws μ F G) (he : FiniteEntropy μ F G) :
    0 ≤ ∫ x, F x * log (F x / G x) ∂μ := by
  simpa using h.cell he (B := Set.univ) (by simpa using h.mass : ∫ x in Set.univ, F x ∂μ = 1)
    (by simpa using h.reference_mass : ∫ x in Set.univ, G x ∂μ = 1)

/-- Real-valued binary entropy, allowing zeros of the reference density. -/
theorem binary_entropy_finite (h : Laws μ F G) (he : FiniteEntropy μ F G)
    (hB : MeasurableSet B) (hq : ∫ x in B, F x ∂μ = q) (hp : ∫ x in B, G x ∂μ = p) :
    binaryDivergence q p ≤ ∫ x, F x * log (F x / G x) ∂μ := by
  have hqc : ∫ x in Bᶜ, F x ∂μ = 1 - q := by
    rw [setIntegral_compl hB h.integrable_left, h.mass, hq]
  have hpc : ∫ x in Bᶜ, G x ∂μ = 1 - p := by
    rw [setIntegral_compl hB h.integrable_right, h.reference_mass, hp]
  rw [← integral_add_compl hB he.integrable]
  exact add_le_add (h.cell he hq hp) (h.cell he hqc hpc)

/-- Both inequalities of Proposition 5.5 for arbitrary probability densities. -/
theorem binary_entropy (h : Laws μ F G) (hB : MeasurableSet B)
    (hq : ∫ x in B, F x ∂μ = q) (hp : ∫ x in B, G x ∂μ = p) (h₀ : 0 < p) (h₁ : p < 1) :
    (binaryDivergence q p : EReal) ≤ entropy μ F G ∧
    q * log (1 / p) - log 2 ≤ binaryDivergence q p := by
  have hq₀ : 0 ≤ q := (setIntegral_nonneg_of_ae h.nonneg).trans_eq hq
  have hq₁ : q ≤ 1 :=
    hq.symm.trans_le ((setIntegral_le_integral h.integrable_left h.nonneg).trans_eq h.mass)
  refine ⟨?_,binaryDivergence_lower_bound h₀ h₁ hq₀ hq₁⟩
  by_cases he : FiniteEntropy μ F G
  · rw [entropy_of_finite he]
    exact EReal.coe_le_coe (h.binary_entropy_finite he hB hq hp)
  · rw [entropy_of_not_finite he]
    exact le_top

/-- If the density is supported in the event the loss of log 2 disappears. -/
theorem support_cost (h : Laws μ F G) (hB : MeasurableSet B)
    (hs : F =ᵐ[μ.restrict Bᶜ] 0) (hp : ∫ x in B, G x ∂μ = p) (h₀ : 0 < p) (h₁ : p < 1) :
    (log (1 / p) : EReal) ≤ entropy μ F G := by
  have hm := integral_add_compl hB h.integrable_left
  rw [integral_congr_ae hs, h.mass] at hm
  have hq : ∫ x in B, F x ∂μ = 1 := by simpa using hm
  simpa [binaryDivergence] using (h.binary_entropy hB hq hp h₀ h₁).1

end Laws
end FengWangKac.RareEvent
