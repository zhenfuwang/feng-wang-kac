import FengWangKac.SharpGroupRaw
import FengWangKac.SharpGroupMoment

/-!
# From one-coordinate envelopes to moments of a group
-/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Ghost
open Rosenthal

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {m n r : ℕ} {B C : ℝ}

structure Envelope (μ : Measure α) (n r : ℕ) (d : α → ℝ) (B : ℝ) : Prop where
  bounded : Test d
  nonneg : ∀ x, 0 ≤ d x
  scale : 0 ≤ B
  first : (∫ y, d y ∂μ) ≤ B
  last : (n:ℝ) * (∫ y, d y ^ r ∂μ) ≤ (n*B)^r

variable [IsProbabilityMeasure μ] [NormedAddCommGroup E]
  {d : α → ℝ} {u : α → E}

def repeated (n : ℕ) (u : α → E) (_ : Fin n) (x : α) := u x

theorem repeated_value (hu : StronglyMeasurable u) (n : ℕ) :
    StronglyMeasurable (value (repeated n u)) :=
  Finset.stronglyMeasurable_fun_sum (f := fun i (X : Fin n → α) => u (X i)) univ fun i _ =>
    hu.comp_measurable (measurable_pi_apply i)

theorem Envelope.weight_bound (h : Envelope μ n r d B) (hn : 0 < n) (hr : 0 < r)
    (hu : StronglyMeasurable u) (hc : 0 ≤ C) (he : ∀ x, ‖u x‖^2 ≤ C * d x) :
    Moment (law μ n) r (weight (repeated n u)) (C * (rawCost r * (n*B))) := by
  have h₁ := statistic_moment hn hr h.bounded h.nonneg h.scale h.first h.last
  refine (h₁.scale_left hc).of_le ?_ (ae_of_all _ fun _ => sum_nonneg fun _ _ =>
    sq_nonneg _) (ae_of_all _ fun X => ?_)
  · exact (Finset.measurable_fun_sum (f := fun i (X : Fin n → α) => ‖u (X i)‖^2) univ fun i _ =>
      ((hu.comp_measurable (measurable_pi_apply i)).norm.measurable.pow_const 2)).aemeasurable
  change (∑ i, ‖u (X i)‖^2) ≤ C * (∑ i, d (X i))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => he _

theorem Envelope.integrable (h : Envelope μ n r d B)
    (hu : StronglyMeasurable u) (he : ∀ x, ‖u x‖^2 ≤ C * d x) : Integrable u μ := by
  refine ((integrable_const (1:ℝ)).add'' ((h.bounded.integ μ).const_mul C)).mono'
    hu.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  nlinarith [sq_nonneg (‖u x‖ - 1),he x]

end FengWangKac.Sharp.Ghost
