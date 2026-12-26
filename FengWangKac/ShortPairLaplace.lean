import FengWangKac.ShortPairGradient

/-!
# Smoothness of the Laplace transform

All linear exponential moments suffice for differentiating the Laplace
transform arbitrarily often. One derivative multiplies the integrand
by a linear functional, which is absorbed by one extra exponential.
This will give smooth heat tests even for logarithms with quadratic
growth at infinity.
-/

noncomputable section
open MeasureTheory Real Filter Metric InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.ShortPair

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {g : Velocity → E}

def laplace (g : Velocity → E) (x : Velocity) := ∫ y, exp ⟪y,x⟫_ℝ • g y

structure Moments (g : Velocity → E) : Prop where
  continuous : Continuous g
  exp_moment : ∀ A : ℝ, Integrable (fun y => exp (A * ‖y‖) * ‖g y‖)

namespace Moments

def lift (g : Velocity → E) (y : Velocity) : Velocity →L[ℝ] E :=
  (toDual ℝ Velocity y).smulRight (g y)

omit [FiniteDimensional ℝ E] in
theorem lifted (h : Moments g) : Moments (lift g) := by
  have hc : Continuous (lift g) :=
    ((ContinuousLinearMap.smulRightL ℝ Velocity E).continuous.comp
      (toDual ℝ Velocity).continuous).clm_apply h.continuous
  refine ⟨hc,fun A => (h.exp_moment (A+1)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id.norm)).mul hc.norm).aestronglyMeasurable ?_⟩
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity),lift,ContinuousLinearMap.norm_smulRight_apply,
    LinearIsometryEquiv.norm_map,add_mul,one_mul,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le) (norm_nonneg _)

omit [FiniteDimensional ℝ E] in
private theorem bound (g : Velocity → E) {x : Velocity} {A : ℝ} (ha : ‖x‖ ≤ A)
    (y : Velocity) : ‖exp ⟪y,x⟫_ℝ • g y‖ ≤ exp (A * ‖y‖) * ‖g y‖ := by
  rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [real_inner_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem integrable (h : Moments g) (x : Velocity) :
    Integrable (fun y => exp ⟪y,x⟫_ℝ • g y) := by
  have hc : Continuous (fun y => exp ⟪y,x⟫_ℝ • g y) :=
    (Real.continuous_exp.comp (continuous_id.inner (𝕜 := ℝ) continuous_const)).smul h.continuous
  exact (h.exp_moment ‖x‖).mono' hc.aestronglyMeasurable (ae_of_all _ (bound g le_rfl))

theorem derivative (h : Moments g) (x : Velocity) :
    HasFDerivAt (laplace g) (laplace (lift g) x) x := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => exp ⟪y,x⟫_ℝ • g y)
    (F' := fun x y => exp ⟪y,x⟫_ℝ • lift g y)
    zero_lt_one (Eventually.of_forall fun v => (h.integrable v).aestronglyMeasurable)
    (h.integrable x) (h.lifted.integrable x).aestronglyMeasurable ?_
    (h.lifted.exp_moment (‖x‖+1)) ?_
  · filter_upwards with y v hv
    rw [mem_ball,dist_eq_norm] at hv
    refine bound (lift g) (x := v) (A := ‖x‖+1) ?_ y
    linarith [norm_sub_norm_le v x]
  · filter_upwards with y v _
    have he := ((innerSL ℝ y).hasFDerivAt (x := v)).exp.smul_const (g y)
    convert he using 1
    ext z
    simp [lift,toDual_apply,smul_smul,mul_comm]

private theorem finite_order (m : ℕ) (h : Moments g) : ContDiff ℝ m (laplace g) := by
  induction m generalizing E with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (h.derivative x).continuousAt)
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h.derivative x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (laplace g) = laplace (lift g) from funext fun x => (h.derivative x).fderiv]
    exact ih h.lifted

theorem smooth (h : Moments g) : ContDiff ℝ ∞ (laplace g) :=
  contDiff_infty.mpr fun m => h.finite_order m

end Moments
end FengWangKac.ShortPair
