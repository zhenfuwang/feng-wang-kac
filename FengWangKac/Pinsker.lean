import FengWangKac.RareEvent
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The sharp Pinsker inequality for densities

Reduce the integral to a binary experiment using Proposition 5.5. The
binary entropy has curvature at least four, with equality at one half.
-/

noncomputable section
open Real MeasureTheory Set

namespace FengWangKac

private def logOddsGap (x : ℝ) := log x - log (1 - x) - 4 * x

private theorem logOddsGap_mono : MonotoneOn logOddsGap (Ioo 0 1) := by
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt logOddsGap (1 / x + 1 / (1 - x) - 4) x := by
    have h := (((hasDerivAt_id' x).log hx.1.ne').sub
      (((hasDerivAt_id' x).const_sub 1).log (sub_pos.mpr hx.2).ne')).sub
      ((hasDerivAt_id' x).const_mul 4)
    simpa only [logOddsGap, neg_div, sub_neg_eq_add, mul_one] using h
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 / x + 1 / (1 - x) - 4)
    (convex_Ioo 0 1) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx' := interior_subset hx
  have hx₀ : 0 < x := hx'.1
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx'.2
  field_simp
  nlinarith [sq_nonneg (2 * x - 1)]

private theorem log_ratio_term (x : ℝ) {y : ℝ} (hy : 0 < y) :
    x * log (x / y) = x * log x - x * log y := by
  by_cases h : x = 0
  · simp [h]
  rw [log_div h hy.ne', mul_sub]

/-- Only the case q ≥ p is needed for the positive part of the density difference. -/
theorem binary_pinsker {q p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hle : p ≤ q) (hq : q ≤ 1) : 2 * (q - p) ^ 2 ≤ binaryDivergence q p := by
  let f (x : ℝ) := x * log x - x * log p +
    ((1 - x) * log (1 - x) - (1 - x) * log (1 - p)) - 2 * (x - p) ^ 2
  have hf : Continuous f := by
    unfold f
    exact (((continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      ((continuous_const.sub continuous_id).mul_log.sub
        ((continuous_const.sub continuous_id).mul continuous_const)))).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hmem (x : ℝ) (hx : x ∈ interior (Icc p 1)) : x ∈ Ioo (0 : ℝ) 1 := by
    rw [interior_Icc] at hx
    exact ⟨hp.trans hx.1, hx.2⟩
  have hderiv (x : ℝ) (hx : x ∈ interior (Icc p 1)) :
      HasDerivAt f (logOddsGap x - logOddsGap p) x := by
    have hu := (hasDerivAt_id' x).const_sub 1
    have hd := (((hasDerivAt_mul_log (hmem x hx).1.ne').sub
      ((hasDerivAt_id' x).mul_const (log p))).add
      (((hasDerivAt_mul_log (sub_pos.mpr (hmem x hx).2).ne').comp x hu).sub
        (hu.mul_const (log (1 - p))))).sub
      ((((hasDerivAt_id' x).sub_const p).pow 2).const_mul 2)
    convert hd using 1
    unfold logOddsGap
    norm_num
    ring
  have hmono : MonotoneOn f (Icc p 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => logOddsGap x - logOddsGap p)
      (convex_Icc _ _) hf.continuousOn (fun x hx => (hderiv x hx).hasDerivWithinAt)
    exact fun x hx => sub_nonneg.mpr (logOddsGap_mono ⟨hp, hp'⟩ (hmem x hx)
      (interior_subset hx).1)
  have hm := hmono (left_mem_Icc.mpr hp'.le) ⟨hle, hq⟩ hle
  rw [binaryDivergence, log_ratio_term _ hp, log_ratio_term _ (sub_pos.mpr hp')]
  unfold f at hm
  linarith

namespace EntropyPair

variable {N : ℕ} {F G : Configuration N → ℝ}

/-- Select the positive part using measurable versions of the densities. -/
theorem exists_positive_event (h : EntropyPair F G) :
    ∃ B : Set (Configuration N), MeasurableSet B ∧
      (∫ V, |F V - G V|) = 2 * ((∫ V in B, F V) - ∫ V in B, G V) := by
  have hf := h.integrable_left.aemeasurable
  have hg := h.integrable_right.aemeasurable
  let B := {V | hg.mk G V ≤ hf.mk F V}
  have hB : MeasurableSet B := measurableSet_le hg.measurable_mk hf.measurable_mk
  have hi := h.integrable_left.sub h.integrable_right
  have ha : (fun V => |F V - G V|) =ᵐ[volume]
      fun V => 2 * B.indicator (F - G) V - (F - G) V := by
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with V h₁ h₂
    have hv : V ∈ B ↔ G V ≤ F V := by simp only [B, mem_setOf_eq, h₁, h₂]
    by_cases e : V ∈ B
    · rw [indicator_of_mem e, Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr (hv.mp e))]
      ring
    · rw [indicator_of_notMem e, Pi.sub_apply, abs_of_neg (sub_neg.mpr (lt_of_not_ge
        (mt hv.mpr e)))]
      ring
  refine ⟨B, hB, ?_⟩
  rw [integral_congr_ae ha, integral_sub ((hi.indicator hB).const_mul 2) hi,
    integral_const_mul, integral_indicator hB, integral_sub' h.integrable_left h.integrable_right,
    integral_sub' h.integrable_left.integrableOn h.integrable_right.integrableOn,
    h.mass, h.reference_mass, sub_self, sub_zero]

/-- Csiszár–Kullback–Pinsker in the normalization of Definition 1.1. -/
theorem pinsker (h : EntropyPair F G) (hN : 0 < N) :
    (∫ V, |F V - G V|) ≤ √(2 * N * normalizedEntropy F G) := by
  obtain ⟨B, hB, heq⟩ := h.exists_positive_event
  let p := ∫ V in B, G V
  let q := ∫ V in B, F V
  rw [heq]
  by_cases hlt : p < q
  · have hq : q ≤ 1 :=
      (setIntegral_le_integral h.integrable_left h.nonneg).trans_eq h.mass
    have hq₀ : 0 < q :=
      lt_of_le_of_lt (setIntegral_nonneg_of_ae (h.pos.mono fun _ hv => hv.le)) hlt
    have hb := (binary_pinsker (h.reference_event_pos hq₀) (hlt.trans_le hq) hlt.le hq).trans
      (h.binary_entropy hN hB rfl rfl)
    apply Real.le_sqrt_of_sq_le
    linarith only [hb]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
      (sub_nonpos.mpr (not_lt.mp hlt))).trans (sqrt_nonneg _)

end EntropyPair
end FengWangKac
