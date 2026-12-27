import FengWangKac.SharpDifferenceControl
import FengWangKac.SharpCommonKernel

/-! # Local averages of ordered derivatives on a ball -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

abbrev disk := closedBall (0 : Velocity) 1

def mean (R : ℝ) (u : Velocity → ℝ) (v : Velocity) : ℝ := ∫ y in disk, u (v - R • y)

theorem mean_nonneg (hu : ∀ z, 0 ≤ u z) (R : ℝ) (v : Velocity) : 0 ≤ mean R u v :=
  integral_nonneg (fun _ => hu _)

theorem mean_int (hu : Continuous u) (R : ℝ) (v : Velocity) :
    IntegrableOn (fun y => u (v - R • y)) disk :=
  (hu.comp (continuous_const.sub (continuous_const.smul continuous_id))).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

theorem shift_mem (hR : 0 < R) (v : Velocity) {y : Velocity} (hy : ‖y‖ ≤ 1) :
    v - R • y ∈ closedBall v R := by
  rw [mem_closedBall,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,Real.norm_of_nonneg hR.le]
  exact mul_le_of_le_one_right hR.le hy

theorem commute (hu : ContDiff ℝ ∞ u) (hR : 0 < R) (I : Word) :
    partialD I (Sharp.smooth R u) = Sharp.smooth R (partialD I u) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [HigherBernstein.cons,ih,HigherBernstein.cons]
    funext v
    exact smooth_derivative ((HigherBernstein.smooth hu I).of_le (by simp)) hR v (basis i)

theorem mean_deriv (I : Word) :
    ∃ C > (0:ℝ), ∀ {u b : Velocity → ℝ} {R : ℝ}, ContDiff ℝ ∞ u → Continuous b →
      (∀ x, |u x| ≤ b x) → 0 < R → ∀ v,
      R^I.length * |Sharp.smooth R (partialD I u) v| ≤ C * mean R b v := by
  have hk := (HigherBernstein.smooth kernel_smooth I).continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Velocity) 1).exists_bound_of_continuousOn hk.continuousOn
  refine ⟨1+|C|,by positivity,fun {u b R} hu hb hub hR v => ?_⟩
  rw [← commute hu hR,Common.smooth_partial hu.continuous hR,
    abs_mul,abs_of_pos (by positivity : 0 < R⁻¹ ^ I.length),
    ← mul_assoc,← mul_pow,mul_inv_cancel₀ hR.ne',one_pow,one_mul]
  let F := fun y => partialD I kernel y * u (v - R • y)
  have he : (∫ y in disk, F y) = ∫ y, F y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : partialD I kernel y = 0 := by
      by_contra hn
      exact hy (by simpa [disk] using Common.kernel_support_partial I y hn)
    simp [F,hz]
  change |∫ y, F y| ≤ _
  rw [← he,mean,← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  have hi := Common.average_int hk (Common.kernel_compact_partial I) hu.continuous R v
  apply setIntegral_mono_on hi.abs.integrableOn ((mean_int hb R v).const_mul _)
    measurableSet_closedBall
  intro y hy
  have hy' := (hC y hy).trans ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
  rw [Real.norm_eq_abs] at hy'
  dsimp only [F]
  rw [abs_mul]
  exact mul_le_mul hy' (hub _) (abs_nonneg _) (by positivity)

end FengWangKac.Sharp.Difference
