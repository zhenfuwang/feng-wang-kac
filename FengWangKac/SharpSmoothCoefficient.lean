import FengWangKac.SharpSmoothProfile
import FengWangKac.LandauSecondTransfer

/-!
# Local Lipschitz control of the Coulomb coefficients

Both a matrix entry and a component of the Coulomb drift are bounded
by one plus the inverse square on the unit ball. In the convolution
we translate the density to keep this singularity fixed.
-/

noncomputable section
open MeasureTheory Real Metric Set

namespace FengWangKac.Sharp

structure PairKernel (k : Velocity → ℝ) : Prop where
  measurable : Measurable k
  bound : ∀ z, ‖k z‖ ≤ 1 + fluxSingularity z

def coeff (k f : Velocity → ℝ) (v : Velocity) := ∫ w, k (v-w) * f w

namespace PairKernel

variable {k f : Velocity → ℝ} {l L K a G h : ℝ}

theorem integral (k f : Velocity → ℝ) (v : Velocity) :
    coeff k f v = ∫ z, k z * f (v-z) := by
  rw [coeff,← integral_sub_left_eq_self _ volume v]
  simp only [sub_sub_cancel]

theorem estimate (hk : PairKernel k) (ha : 0 < a) (v z : Velocity) :
    ‖k z‖ * exp (-a * ‖v-z‖^2) ≤ fluxEnvelope a v (v-z) := by
  have hz : 0 ≤ fluxSingularity z := indicator_nonneg (fun _ _ => by positivity) _
  refine (mul_le_mul_of_nonneg_right (hk.bound z) (exp_pos _).le).trans ?_
  rw [add_mul,one_mul,fluxEnvelope,sub_sub_cancel]
  exact add_le_add le_rfl (mul_le_of_le_one_right hz
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))))

theorem dominated (hk : PairKernel k) (ha : 0 < a) (hK : 0 ≤ K)
    (hc : Continuous f) (hu : ∀ w, ‖f w‖ ≤ K * exp (-a * ‖w‖^2)) (v : Velocity) :
    Integrable (fun z => k z * f (v-z)) ∧
    (∫ z, ‖k z * f (v-z)‖) ≤ K * fluxEnvelopeMass a := by
  let M := fun z => K * fluxEnvelope a v (v-z)
  have hi : Integrable M := ((integrable_comp_sub_left _ v).mpr
    (fluxEnvelope_integrable ha v)).const_mul K
  have he (z) : ‖k z * f (v-z)‖ ≤ M z := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hk.estimate ha v z) hK
  have hj : Integrable (fun z => k z * f (v-z)) :=
    hi.mono' (hk.measurable.mul (hc.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable (ae_of_all _ he)
  refine ⟨hj,(integral_mono hj.norm hi he).trans_eq ?_⟩
  unfold M
  rw [integral_const_mul,integral_sub_left_eq_self,integral_fluxEnvelope ha]

private theorem shifted_gaussian_bound (ha : 0 < a) {x y : Velocity}
    (hxy : ‖x - y‖ ≤ 1) :
    exp (-a * ‖x‖ ^ 2) ≤ exp a * exp (-(a / 2) * ‖y‖ ^ 2) := by
  have hy : ‖y‖ ≤ ‖x‖ + 1 := by linarith only [hxy, abs_le.mp (abs_norm_sub_norm_le x y)]
  have hs : ‖y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + 1) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg (‖x‖ - 1)]
  rw [← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hs ha.le]

theorem near (hk : PairKernel k) (ha : 0 < a) (hK : 0 ≤ K)
    (hd : Differentiable ℝ f) (hu : ∀ v, ‖f v‖ ≤ K * exp (-a * ‖v‖^2))
    (hG : 0 ≤ G) (h₁ : ∀ v, ‖fderiv ℝ f v‖ ≤ G * exp (-a * ‖v‖^2))
    {v w : Velocity} (hh' : h ≤ 1) (hw : w ∈ closedBall v h) :
    |coeff k f w - coeff k f v| ≤ G * exp a * fluxEnvelopeMass (a/2) * h := by
  let g := fun x : Velocity => f (x + (w-v)) - f x
  have hg : Continuous g := (hd.continuous.comp (continuous_id.add continuous_const)).sub
    hd.continuous
  rw [mem_closedBall,dist_eq_norm] at hw
  have hh := (norm_nonneg _).trans hw
  have hb (x) : ‖g x‖ ≤ G * exp a * h * exp (-(a/2) * ‖x‖^2) := by
    have hbd (y) (hy : y ∈ closedBall x 1) :
        ‖fderiv ℝ f y‖ ≤ G * exp a * exp (-(a/2) * ‖x‖^2) := by
      rw [mem_closedBall,dist_eq_norm] at hy
      rw [mul_assoc]
      exact (h₁ y).trans (mul_le_mul_of_nonneg_left (shifted_gaussian_bound ha hy) hG)
    have hs := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) hbd (x := x) (y := x + (w-v)) (mem_closedBall_self zero_le_one)
      (by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]; exact hw.trans hh')
    rw [add_sub_cancel_left] at hs
    rw [mul_right_comm (G * exp a)]
    exact hs.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hi := fun x => (hk.dominated ha hK hd.continuous hu x).1
  have he : coeff k f w - coeff k f v = ∫ z, k z * g (v-z) := by
    rw [integral,integral,← integral_sub (hi w) (hi v)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only [g]
    rw [show v-z+(w-v) = w-z by abel,mul_sub]
  rw [he,← Real.norm_eq_abs,mul_right_comm (G * exp a)]
  exact (norm_integral_le_integral_norm _).trans
    (hk.dominated (half_pos ha) (by positivity : 0 ≤ G * exp a * h) hg hb v).2

theorem local_control (hk : PairKernel k) (hw : FluxWeight f K a)
    (hd : Differentiable ℝ f) (hp : ∀ v, 0 < f v) (hG : 0 ≤ G)
    (h₁ : ∀ v, ‖logGradient f v‖ ≤ G * bracket v)
    {v w : Velocity} (hh' : h ≤ 1) (hy : w ∈ closedBall v h) :
    |coeff k f w - coeff k f v| ≤ (G*K) * exp a * fluxEnvelopeMass (a/2) * h := by
  refine hk.near hw.pos hw.nonneg hd ?_ (mul_nonneg hG hw.nonneg)
    (hw.gaussian_derivative hd hp hG h₁) hh' hy
  intro v
  exact (le_mul_of_one_le_right (norm_nonneg _) (by rw [bracket_sq]; simp)).trans
    (hw.pointwise_bound hd.continuous v)

end PairKernel
end FengWangKac.Sharp
