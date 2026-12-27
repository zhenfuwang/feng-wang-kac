import FengWangKac.SharpGroupCost
import FengWangKac.SharpGroupMoment

/-!
# A centered sum times an independent multiplier

The multiplier lives on a separate sample under the reference law.
The changed law is allowed to couple all labels.
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n r : ℕ} {a B C : ℝ} {R : (Fin n → α) × β → ℝ}
  {U : α → E} {Z : β → ℝ}

def reserveTest (n : ℕ) (U : α → E) (Z : β → ℝ) (t : β) (_ : Fin n) (x : α) :=
  Z t • U x

omit [CompleteSpace E] [MeasurableSpace β] [IsProbabilityMeasure ν] in
theorem reserve_deviation (hi : Integrable U μ) (he : (∫ x, U x ∂μ) = 0)
    (Z : β → ℝ) (X : Fin n → α) (t : β) :
    deviation μ (reserveTest n U Z) X t = Z t • (∑ i, U (X i)) := by
  have hu (Y : Fin n → α) : value (reserveTest n U Z t) Y = Z t • value (repeated n U) Y := by
    simp only [value,reserveTest,repeated,smul_sum]
  simp only [deviation,hu,integral_smul,repeated_integral hi,he,smul_zero,sub_zero]
  rfl

theorem Budget.reserve_cost (h : Budget ((law μ n).prod ν) R (label (fun x => ‖U x‖^2)) C)
    (hu : StronglyMeasurable U) (hi : Integrable U μ) (he : (∫ x, U x ∂μ) = 0)
    (hz : Measurable Z) (hb : Moment ν r (fun t => Z t ^ 2) B)
    (ha : 0 ≤ a) (hr : 0 < r) (har : a + (r:ℝ)⁻¹ ≤ 1) :
    Integrable (fun z => R z^a * (Z z.2 ^ 2 * ‖∑ i, U (z.1 i)‖^2)) ((law μ n).prod ν) ∧
      (∫ z, R z^a * (Z z.2 ^ 2 * ‖∑ i, U (z.1 i)‖^2) ∂(law μ n).prod ν) ≤
        (4 + 2*symCost r) * B * (n*C) := by
  have hm : StronglyMeasurable (fun z : (Fin n → α) × β =>
      value (reserveTest n U Z z.2) z.1) := by
    refine Finset.stronglyMeasurable_fun_sum
      (f := fun i (z : (Fin n → α) × β) => Z z.2 • U (z.1 i)) univ fun i _ => ?_
    exact (hz.comp measurable_snd).stronglyMeasurable.smul
      (hu.comp_measurable ((measurable_pi_apply i).comp measurable_fst))
  have hs (X) : Sample ν (reserveTest n U Z) (fun _ x => B * ‖U x‖^2) r X := by
    intro i
    simpa only [reserveTest,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm] using
      hb.scale_left (sq_nonneg ‖U (X i)‖)
  have h₁ := h.deviation_cost hb.scale hm hs ha hr har
  simpa only [reserve_deviation hi he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] using h₁

end FengWangKac.Sharp.Ghost
