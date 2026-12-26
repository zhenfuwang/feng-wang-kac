import FengWangKac.MollifiedScore
import FengWangKac.KacRound

/-!
# Uniform bounds for the radial mollification

A common Gaussian envelope passes to the convolution at every scale
because its support is contained in a unit configuration ball.
-/

noncomputable section
open MeasureTheory Real

namespace FengWangKac

variable {N : ℕ} {F : Configuration N → ℝ}

/-- Any common bounds valid almost everywhere in a unit neighborhood
are valid pointwise at the center after mollification. -/
theorem roundMollify_bounds (hi : Integrable F) {a b : ℝ} {V : Configuration N}
    (hb : ∀ᵐ W ∂volume, ‖V - W‖ ≤ 1 → a ≤ F W ∧ F W ≤ b) (n : ℕ) :
    a ≤ roundMollify n F V ∧ roundMollify n F V ≤ b := by
  have ik := Integrable.of_integral_ne_zero ((roundBump_shift_mass n V).trans_ne one_ne_zero)
  have ig := roundMollify_integrand hi.locallyIntegrable n V
  have he (x : ℝ) : (∫ W, roundBump n (V - W) * x) = x := by
    rw [integral_mul_const, roundBump_shift_mass, one_mul]
  have hh : ∀ᵐ W ∂volume, roundBump n (V - W) * a ≤ roundBump n (V - W) * F W ∧
      roundBump n (V - W) * F W ≤ roundBump n (V - W) * b := by
    filter_upwards [hb] with W hw
    by_cases hz : roundBump n (V - W) = 0
    · simp [hz]
    have hs : V - W ∈ Function.support (roundBump n) := hz
    have hdist := roundBump_tsupport n (subset_tsupport _ hs)
    rw [Metric.mem_closedBall, dist_zero_right] at hdist
    have hu : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    obtain ⟨h₁,h₂⟩ := hw (hdist.trans hu)
    exact ⟨mul_le_mul_of_nonneg_left h₁ (roundBump_nonneg _ _),
      mul_le_mul_of_nonneg_left h₂ (roundBump_nonneg _ _)⟩
  exact ⟨(he a).symm.trans_le (integral_mono_ae (ik.mul_const a) ig (hh.mono fun _ h => h.1)),
    (integral_mono_ae ig (ik.mul_const b) (hh.mono fun _ h => h.2)).trans_eq (he b)⟩

variable {C c D d : ℝ}

/-- Global Gaussian bounds with constants independent of the scale. -/
theorem roundMollify_gaussian (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hi : Integrable F)
    (hb : ∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W))
    (n : ℕ) (V : Configuration N) :
    d * exp (-(4 * D) * energy V) ≤ roundMollify n F V ∧
      roundMollify n F V ≤ C * exp (-(c / 4) * energy V) := by
  refine roundMollify_bounds hi ?_ n
  filter_upwards [hb] with W hw hdist
  have hrev : ‖W - V‖ ≤ 1 := by rwa [norm_sub_rev]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le) hw.1
    linarith only [mul_le_mul_of_nonneg_left (energy_le_of_unit_distance hrev) hD.le]
  · refine hw.2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le)
    linarith only [mul_le_mul_of_nonneg_left (energy_le_of_unit_distance hdist) hc.le]

theorem roundMollify_positive (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    (hi : Integrable F)
    (hb : ∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W))
    (n : ℕ) (V : Configuration N) : 0 < roundMollify n F V :=
  (mul_pos hd (exp_pos _)).trans_le (roundMollify_gaussian hC hc hD hd hi hb n V).1

/-- On a given compact set both constants can be fixed before choosing
the density or the mollification scale. -/
theorem roundMollify_compact_bounds (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) (hd : 0 < d)
    {K : Set (Configuration N)} (hK : IsCompact K) :
    ∃ a > (0 : ℝ), ∀ F : Configuration N → ℝ, Integrable F →
      (∀ᵐ W ∂volume, d * exp (-D * energy W) ≤ F W ∧ F W ≤ C * exp (-c * energy W)) →
      ∀ n : ℕ, ∀ V ∈ K, a ≤ roundMollify n F V ∧ roundMollify n F V ≤ C := by
  obtain ⟨R,hR⟩ := (hK.image contDiff_energy.continuous).bddAbove
  refine ⟨d * exp (-(4 * D) * R), by positivity, ?_⟩
  intro F hi hb n V hV
  obtain ⟨hl,hu⟩ := roundMollify_gaussian hC hc hD hd hi hb n V
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le) hl,
    hu.trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr ?_))⟩
  · exact mul_le_mul_of_nonpos_left (hR (Set.mem_image_of_mem _ hV)) (neg_nonpos.mpr (by positivity))
  · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      ((Nat.cast_nonneg N).trans (energy_ge_count V))

end FengWangKac
