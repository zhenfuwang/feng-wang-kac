import FengWangKac.ShortTailBranch

/-! # The high branch in Lemma 3.3 at the initial time -/

noncomputable section
open MeasureTheory Real

namespace FengWangKac.ShortTail

theorem initial_entropy {n : ℕ} (hn : 0 < n) {a : InitialBounds} {f : Velocity → ℝ}
    (hi : InitialDensity a f) :
    discarded a.L₀ f n * normalizedEntropy (N := n)
      (localizedDensity (weight a.L₀) (tensorDensity f) (discarded a.L₀ f n))
      (tensorDensity f) ≤ 2 * exp (-2 * (n:ℝ)) := by
  let q := discarded a.L₀ f n
  have hq : 0 < q := discarded_pos hn hi
  have ht : q ≤ exp (-2 * (n:ℝ)) :=
    cutoffMass_tail_of_gaussian hn a.gaussian_pos hi.nonneg hi.mass
      (ae_of_all _ hi.gaussian) (smoothCutoff_measurable a.L₀)
      (smoothCutoff_range _) (smoothCutoff_one _)
  have hi' := tensorDensity_integrable (N := n)
    (Integrable.of_integral_ne_zero (hi.mass.trans_ne one_ne_zero))
  have hχ : (∫ V : Configuration n, weight a.L₀ V * tensorDensity f V) = q :=
    (energyCutoff_mass hn (ae_of_all _ (tensorDensity_nonneg hi.nonneg)) hi'
      (tensorDensity_mass_one hi.mass) (smoothCutoff_measurable a.L₀)
      (smoothCutoff_range _) (smoothCutoff_one _)).1
  have hb := normalizedEntropy_localized_initial hq hχ (ae_of_all _ (weight_range _))
    (ae_of_all _ (tensorDensity_pos hi.pos)) hi'
  refine (mul_le_mul_of_nonneg_left hb hq.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [highEnergy_normalization_cost hn hq ht]

end FengWangKac.ShortTail
