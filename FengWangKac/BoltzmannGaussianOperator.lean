import FengWangKac.BoltzmannBoundedFrequency

/-! # Pointwise collision and projection bounds at finite frequency -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}

def gaussianFloor (c A R : ℝ) := c * exp (-A * R^2)
def collisionBound (C a L : ℝ) := L * C^2 * ∫ w : Velocity, exp (-a * ‖w‖^2)

namespace TwoGaussians

theorem floor_pos (h : TwoGaussians f c C a A) (R : ℝ) :
    0 < gaussianFloor c A R := mul_pos h.lower_pos (exp_pos _)

theorem local_floor (h : TwoGaussians f c C a A) {v : Velocity} (hv : ‖v‖ ≤ R) :
    gaussianFloor c A R ≤ f v := by
  refine le_trans ?_ (h.lower v)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (norm_nonneg _) hv 2) (neg_nonpos.mpr h.exponent.le))) h.lower_pos.le

theorem upper_const (h : TwoGaussians f c C a A) (v : Velocity) : f v ≤ C := by
  refine (h.upper v).trans (mul_le_of_le_one_right h.upper_pos.le ?_)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.decay.le)
    (sq_nonneg _))

theorem pair_generator (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) (p : Pair) :
    ‖W.pair.generator (product f f) p‖ ≤ L * (C^2 * pairBell a p) := by
  have hp : 0 ≤ C^2 * pairBell a p := mul_nonneg (sq_nonneg _) (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb.bound p) hp)
  rw [Jump.frequency,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hb.integrable p).mul_const _)
  filter_upwards with σ
  rw [norm_mul,Real.norm_of_nonneg (W.pair.nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (W.pair.nonneg _)
  rw [Jump.move,Rate.pair_target,Real.norm_eq_abs,abs_le]
  exact ⟨neg_le_sub_iff_le_add.mpr ((h.pair_upper p).trans
    (le_add_of_nonneg_left (product_pos hf _).le)),
    (sub_le_self _ (product_pos hf p).le).trans (h.outgoing_upper (p,σ))⟩

theorem collision (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) (v : Velocity) :
    |Q W f f v| ≤ collisionBound C a L := by
  rw [← Real.norm_eq_abs,Q,collisionBound,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((gaussian_integrable_velocity h.decay).const_mul _)
  filter_upwards with w
  refine (h.pair_generator hf hb (v,w)).trans ?_
  rw [← mul_assoc,pairBell]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.nonneg (sq_nonneg _))
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_left (sq_nonneg ‖v‖)) (neg_nonpos.mpr h.decay.le))

theorem local_projection (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hb : W.pair.Bounded L) {v : Velocity} (hv : ‖v‖ ≤ R) :
    |projection W f v| ≤ collisionBound C a L / gaussianFloor c A R := by
  rw [projection_eq hf W,abs_div,abs_of_pos (hf.pos v)]
  exact (div_le_div_of_nonneg_right (h.collision hf hb v) (hf.pos v).le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (h.collision hf hb v))
      (h.floor_pos R) (h.local_floor hv))

end TwoGaussians
end FengWangKac.Boltzmann
