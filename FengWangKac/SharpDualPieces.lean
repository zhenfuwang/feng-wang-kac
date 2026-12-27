import FengWangKac.ContinuumIntegrability
import FengWangKac.SharpDualLift
import FengWangKac.SharpDualEnvelope

/-! # Endpoint bounds for the two pieces of the lifted flux -/

noncomputable section
open MeasureTheory Real
namespace FengWangKac.Sharp.DualFlux

variable {φ : Velocity → Velocity} {W : Velocity → ℝ}

def outer (N : ℕ) (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  if 1 ≤ N * ‖z.2-z.1‖^2 then lifted φ z else 0

def innerPart (N : ℕ) (φ : Velocity → Velocity) (z : Velocity × Velocity) :=
  if N * ‖z.2-z.1‖^2 < 1 then lifted φ z else 0

theorem parts (N : ℕ) (φ : Velocity → Velocity) : outer N φ + innerPart N φ = lifted φ := by
  funext z
  simp only [Pi.add_apply,outer,innerPart,← not_le]
  split <;> simp_all

theorem measurable_outer (hφ : Measurable φ) (N : ℕ) : Measurable (outer N φ) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    (measurable_lifted hφ) measurable_const

theorem measurable_innerPart (hφ : Measurable φ) (N : ℕ) : Measurable (innerPart N φ) :=
  Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    (measurable_lifted hφ) measurable_const

def cost (φ : Velocity → Velocity) (v : Velocity) := metricSq v (φ v)

theorem cost_measurable (hc : Continuous φ) : Measurable (cost φ) := by
  have hm : Continuous (fun v => cross v (φ v)) :=
    Continuum.continuous_cross continuous_id hc
  have hw : Measurable weight := by unfold weight bracket; fun_prop
  exact hw.mul ((hc.norm.measurable.pow_const 2).add (hm.norm.measurable.pow_const 2))

private theorem endpoint {a b c d : ℝ} (ha : a^2 ≤ c*d) (hb : b^2 ≤ c*d) :
    (a+b)^2 ≤ 4*c*d := by
  nlinarith only [ha,hb,sq_nonneg (a-b)]

theorem outer_bound (N : ℕ) (φ : Velocity → Velocity) (x y : Velocity) :
    ‖outer N φ (x,y)‖^2 ≤ 4 * max (cost φ x) (cost φ y) * far N y x := by
  by_cases hz : 1 ≤ N * ‖y-x‖^2
  · simp only [outer,far,if_pos hz,lifted_sub]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (endpoint ?_ ?_)
    · rw [raiseDual_sq]
      exact (coulomb_dual (Or.inl rfl) _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (singular_nonneg _ _))
    · rw [raiseDual_sq]
      exact (coulomb_dual (Or.inr rfl) _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (singular_nonneg _ _))
  simp [outer,far,hz]

theorem inner_bound (N : ℕ) (hn : ∀ v, 0 ≤ W v)
    (hd : ∀ v w, ‖φ v-φ w‖ ≤ ‖v-w‖*(W v+W w)) (x y : Velocity) :
    ‖innerPart N φ (x,y)‖^2 ≤ 4 * max (W x ^ 2) (W y ^ 2) * near N y x := by
  by_cases hz : N * ‖y-x‖^2 < 1
  · simp only [innerPart,near,if_pos hz]
    have ha := lifted_near (add_nonneg (hn y) (hn x)) φ (hd y x)
    rw [mul_comm (4 * _)]
    refine ha.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg
      (add_nonneg (bracket_pos y).le (bracket_pos x).le) _))
    simpa only [mul_one] using endpoint (a := W y) (b := W x)
      (c := max (W x ^ 2) (W y ^ 2)) (d := 1)
      (by rw [mul_one]; exact le_max_right _ _) (by rw [mul_one]; exact le_max_left _ _)
  simp [innerPart,near,hz]

end FengWangKac.Sharp.DualFlux
