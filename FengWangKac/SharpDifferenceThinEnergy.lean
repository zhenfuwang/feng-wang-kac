import FengWangKac.SharpDifferenceEnergy
import FengWangKac.SharpSmoothMixed
import FengWangKac.FluxEnvelope

/-! # The square integral of the inverse fourth root from a Gaussian tail -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}
variable {N D : ℝ}

def tailRoot (c Q : ℝ) := √(Q * ∫ v : Velocity, exp (-c * ‖v‖^2))

theorem tailRoot_nonneg (c Q : ℝ) : 0 ≤ tailRoot c Q := sqrt_nonneg _

theorem inverse_energy (ht : Tail s c Q) (hc : 0 < c) (hs : ContDiff ℝ ∞ s)
    (hp : ∀ v, 0 < s v) :
    Energy s (fun v => (root s 1 v)⁻¹) (tailRoot c Q) := by
  have hm := (root_smooth hs hp 1).continuous.measurable.inv
  have hu : Measurable (fun v => (root s 1 v)⁻¹^2 * s v) :=
    (hm.pow_const 2).mul hs.continuous.measurable
  have hi := gaussian_integrable_velocity hc
  have he (v : Velocity) : ((root s 1 v)⁻¹^2 * s v)^2 =
      s v * exp (c * ‖v‖^2) * exp (-c * ‖v‖^2) := by
    have hr := root_pos s 1 v
    rw [mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,mul_one,
      ← root_fourth hp v]
    field_simp
  obtain ⟨hj,hb⟩ := integral_cauchy_of_measurable ht.int hu.aemeasurable hi
    (ae_of_all _ fun v => ⟨mul_nonneg (hp v).le (exp_pos _).le,(exp_pos _).le,(he v).le⟩)
  refine ⟨hm,fun _ => (inv_pos.mpr (root_pos _ _ _)).le,hj,
    Real.le_sqrt_of_sq_le (hb.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right ht.bound (integral_nonneg fun _ => (exp_pos _).le)

theorem thin_energy (ht : Tail s c Q) (hc : 0 < c) (hs : ContDiff ℝ ∞ s)
    (hp : ∀ v, 0 < s v) (N C : ℝ) :
    Energy s (thin s N C) ((18*C^2/N^2)^2 * tailRoot c Q) :=
  (inverse_energy ht hc hs hp).scale (by positivity : 0 ≤ 18*C^2/N^2)

end FengWangKac.Sharp.Difference
