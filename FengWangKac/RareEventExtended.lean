import FengWangKac.RareEventGeneral

/-!
# Exponentially rare events without a positivity assumption

The constant in Proposition 5.5 is the same as for the strictly positive
reference law. We first prove the bound for the real entropy integral and
then include singular laws and infinite positive entropy.
-/

noncomputable section

open MeasureTheory Real

namespace FengWangKac.RareEvent

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ}
  {B : Set α} {N : ℕ} {C c : ℝ}

/-- Relative entropy divided by the particle count. -/
def perParticle (N : ℕ) (μ : Measure α) (F G : α → ℝ) : EReal :=
  ↑((N : ℝ)⁻¹) * entropy μ F G

theorem perParticle_of_finite (N : ℕ) (he : FiniteEntropy μ F G) :
    perParticle N μ F G = ↑((N : ℝ)⁻¹ * ∫ x, F x * log (F x / G x) ∂μ) := by
  rw [perParticle, entropy_of_finite he, EReal.coe_mul]

theorem perParticle_of_not_finite (hN : 0 < N) (he : ¬FiniteEntropy μ F G) :
    perParticle N μ F G = ⊤ := by
  rw [perParticle, entropy_of_not_finite he, EReal.coe_mul_top_of_pos (by positivity)]

/-- The normalized entropy already used for positive products is unchanged. -/
theorem perParticle_eq_normalized {F G : Configuration N → ℝ} (h : EntropyPair F G) :
    perParticle N volume F G = ↑(normalizedEntropy F G) := by
  exact perParticle_of_finite N ⟨h.pos.mono fun _ hp hz => (hp.ne' hz).elim, h.integrable⟩

namespace Laws

/-- The real-valued estimate, valid also for reference probabilities zero and one. -/
theorem rare_event_mass_le_finite (h : Laws μ F G) (he : FiniteEntropy μ F G)
    (hN : 0 < N) (hB : MeasurableSet B) (hC : 0 < C) (hc : 0 < c)
    (hsmall : (∫ x in B, G x ∂μ) ≤ C * exp (-c * N)) :
    (∫ x in B, F x ∂μ) ≤ EntropyPair.rareEventConstant C c *
      ((N : ℝ)⁻¹ * (∫ x, F x * log (F x / G x) ∂μ) + 1 / N) := by
  let q := ∫ x in B, F x ∂μ
  let p := ∫ x in B, G x ∂μ
  let H := ∫ x, F x * log (F x / G x) ∂μ
  have hq : 0 ≤ q := setIntegral_nonneg_of_ae h.nonneg
  have hq₁ : q ≤ 1 := (setIntegral_le_integral h.integrable_left h.nonneg).trans_eq h.mass
  have hH : 0 ≤ H := h.nonneg_entropy he
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  change q ≤ EntropyPair.rareEventConstant C c * ((N : ℝ)⁻¹ * H + 1 / N)
  rcases hq.eq_or_lt with hzero|hpos
  · exact hzero.symm.trans_le
      (mul_nonneg (EntropyPair.rareEventConstant_pos hc).le (by positivity))
  have hp : 0 < p := h.reference_event_pos he hpos
  have hlog₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hl : q * log (1 / p) - log 2 ≤ H := by
    rcases lt_or_ge p 1 with hlt|hge
    · exact (binaryDivergence_lower_bound hp hlt hq hq₁).trans
        (h.binary_entropy_finite he hB rfl rfl)
    · rw [one_div, log_inv]
      exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hq
        (neg_nonpos.mpr (log_nonneg hge))).trans hlog₂)).trans hH
  have hm : c * N - log C ≤ log (1 / p) := by
    have hb := log_le_log hp hsmall
    rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at hb
    rw [one_div, log_inv]
    linarith only [hb]
  have hlog : q * log C ≤ |log C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hq).trans
      (mul_le_of_le_one_left (abs_nonneg _) hq₁)
  apply (mul_le_mul_iff_left₀ (mul_pos hc hn)).mp
  calc
    q * (c * N) ≤ H + |log C| + log 2 := by
      linarith only [hl, mul_le_mul_of_nonneg_left hm hq, hlog]
    _ ≤ (1 + |log C| + log 2) * (H + 1) := by
      linarith only [mul_nonneg (add_nonneg (abs_nonneg (log C)) hlog₂) hH]
    _ = EntropyPair.rareEventConstant C c * ((N : ℝ)⁻¹ * H + 1 / N) * (c * N) := by
      unfold EntropyPair.rareEventConstant
      field_simp

/-- Proposition 5.5, last estimate. The first density need not be supported in B. -/
theorem rare_event_mass_le (h : Laws μ F G) (hN : 0 < N) (hB : MeasurableSet B)
    (hC : 0 < C) (hc : 0 < c) (hsmall : (∫ x in B, G x ∂μ) ≤ C * exp (-c * N)) :
    (↑(∫ x in B, F x ∂μ) : EReal) ≤ ↑(EntropyPair.rareEventConstant C c) *
      (perParticle N μ F G + ↑(1 / (N : ℝ))) := by
  by_cases he : FiniteEntropy μ F G
  · rw [perParticle_of_finite N he, ← EReal.coe_add, ← EReal.coe_mul]
    exact EReal.coe_le_coe (h.rare_event_mass_le_finite he hN hB hC hc hsmall)
  · rw [perParticle_of_not_finite hN he, EReal.top_add_coe,
      EReal.coe_mul_top_of_pos (EntropyPair.rareEventConstant_pos hc)]
    exact le_top

end Laws
end FengWangKac.RareEvent
